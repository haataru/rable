//! Private closed wide scalar direct-call O0 emitter. Retains the exact
//! original source function/check/site identities across independently linked
//! frames; no default/public backend selection, fallback or host execution.
#[cfg(any(test, feature = "own-o0-experimental"))]
use super::wide_call_catalog::selected_ids;
#[cfg(any(test, feature = "own-o0-line-model"))]
use super::{
    copy_contract_evidence::ContractEmission, line_callback_plan::ScalarLine,
    line_contract_emit::guard_entry,
};
#[cfg(not(any(test, feature = "own-o0-line-model")))]
type ContractEmission = ();
use super::{
    asm::{Condition, FunctionId, Register, RelocatableFunction, link_functions},
    wide_call_catalog::WideCallCatalog,
    width_abi::ScalarTransport,
    width_emit::{CheckSite, Emitter, GuardEmission},
    width_lower::{
        Action, Adjacent, GuardSite, Planner, Tail, edges, validate_action_guards,
        validate_actions, word,
    },
    word_width::WordKind,
};
use rable_logic::VerifiedProgram;
use rable_mir::{ExprKind, Function, Place, Statement, Terminator, Ty};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

const MAX_ACTIONS: usize = 16_384;
const MAX_FRAME_WORDS: usize = 256;

fn err(why: &str) -> String {
    format!("private wide O0 direct: {why}")
}
fn asm_err(why: super::asm::AsmError) -> String {
    err(&why.to_string())
}

#[derive(Debug)]
enum WideStep {
    Checked(GuardSite),
    Assign(Vec<Action>),
    Call {
        destination: usize,
        arguments: Vec<Vec<Action>>,
    },
}
#[derive(Debug)]
struct BodyBlock {
    steps: Vec<WideStep>,
    tail: Tail,
}
#[derive(Debug)]
struct BodyPlan<'p> {
    source: &'p Function,
    locals: Vec<WordKind>,
    scratch_words: usize,
    result: WordKind,
    blocks: Vec<BodyBlock>,
}

/// No source body or action plan can be supplied by a caller. The shared
/// exact expression planner reconstructs each original checked predicate.
fn plan_body(
    proof: &VerifiedProgram,
    function: usize,
    transport: ScalarTransport,
) -> Result<BodyPlan<'_>, String> {
    plan_body_mode(proof, function, transport, None)
}
fn plan_body_mode<'p>(
    proof: &'p VerifiedProgram,
    function: usize,
    transport: ScalarTransport,
    #[cfg(any(test, feature = "own-o0-line-model"))] line: Option<&ScalarLine<'p>>,
    #[cfg(not(any(test, feature = "own-o0-line-model")))] line: Option<&()>,
) -> Result<BodyPlan<'p>, String> {
    if line.is_some() && transport != ScalarTransport::Register6 {
        return Err(err("line source retains original six-word transport"));
    }
    let limit = transport.limit();
    let source = proof
        .program()
        .functions
        .get(function)
        .ok_or_else(|| err("original function absent"))?;
    #[cfg(not(any(test, feature = "own-o0-line-model")))]
    if line.is_some() {
        return Err(err("line mode requires explicit model feature"));
    }
    #[cfg(any(test, feature = "own-o0-line-model"))]
    if let Some(line) = line
        && (!std::ptr::eq(proof, line.plan().ordinary)
            || !std::ptr::eq(source, line.frame(function)?.source))
    {
        return Err(err("exact selected line source frame differs"));
    }
    if !source.verified
        || !source.total
        || source.params.len() > limit
        || source.locals.len() > MAX_FRAME_WORDS
        || source.blocks.is_empty()
        || source.blocks.len() > super::MAX_BLOCKS
        || source.entry >= source.blocks.len()
        || (line.is_none()
            && source
                .requires
                .iter()
                .any(|e| e.ty != Ty::Bool || e.kind != ExprKind::Bool(true)))
    {
        return Err(err(
            "original direct function shape outside closed scalar subset",
        ));
    }
    let locals = source
        .locals
        .iter()
        .map(|l| word(&l.ty))
        .collect::<Result<Vec<_>, _>>()?;
    let result = word(&source.ret)?;
    let mut p = Planner {
        locals: &locals,
        scratch: 0,
        actions: 0,
    };
    let mut check_ids = BTreeSet::new();
    let mut blocks = Vec::new();
    for (block, body) in source.blocks.iter().enumerate() {
        let dead = proof.block_unreachable(&source.name, block);
        let mut steps = Vec::new();
        let mut adjacent = None;
        for (statement, operation) in body.statements.iter().enumerate() {
            p.actions = p
                .actions
                .checked_add(1)
                .filter(|&n| n <= MAX_ACTIONS)
                .ok_or_else(|| err("body action budget"))?;
            match operation {
                Statement::Check {
                    id,
                    kind,
                    predicate,
                    ..
                } => {
                    if !check_ids.insert(*id) || (!dead && !proof.check_proved(&source.name, *id)) {
                        return Err(err("original function check not uniquely retained/proved"));
                    }
                    let site = GuardSite {
                        block,
                        statement,
                        id: *id,
                        kind: *kind,
                    };
                    adjacent = Some(Adjacent { site, predicate });
                    steps.push(WideStep::Checked(site));
                }
                Statement::Assign {
                    place: Place::Local(local),
                    value,
                } => {
                    let kind = word(&value.ty)?;
                    if locals.get(*local) != Some(&kind) {
                        return Err(err("assignment kind differs"));
                    }
                    let bound = adjacent.take();
                    let mut actions = p.value(value, bound)?;
                    p.push(
                        &mut actions,
                        Action::Store {
                            local: *local,
                            kind,
                        },
                    )?;
                    validate_action_guards(&actions, bound.map(|a| a.site))?;
                    steps.push(WideStep::Assign(actions));
                }
                Statement::Assign { .. } => return Err(err("nonlocal destination unsupported")),
                Statement::Call { dest, args, .. } => {
                    adjacent = None;
                    if *dest >= locals.len() || args.len() > limit {
                        return Err(err("call destination/arity"));
                    }
                    let mut arguments = Vec::new();
                    // Source MIR already materializes checked argument
                    // expressions. An argument may not borrow an adjacent
                    // check belonging to another operation or another arg.
                    for arg in args {
                        let ops = p.value(arg, None)?;
                        validate_action_guards(&ops, None)?;
                        arguments.push(ops);
                    }
                    steps.push(WideStep::Call {
                        destination: *dest,
                        arguments,
                    });
                }
            }
        }
        let target = |to: usize| {
            if to < source.blocks.len() {
                Ok(to)
            } else {
                Err(err("source branch target absent"))
            }
        };
        let tail = match &body.terminator {
            Terminator::Goto(to) => Tail::Jump(target(*to)?),
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } if condition.ty == Ty::Bool => {
                let bound = adjacent.take();
                let condition = p.value(condition, bound)?;
                validate_action_guards(&condition, bound.map(|a| a.site))?;
                Tail::Branch {
                    condition,
                    yes: target(*then_block)?,
                    no: target(*else_block)?,
                }
            }
            Terminator::Return(value) if value.ty == source.ret => {
                let bound = adjacent.take();
                let ops = p.value(value, bound)?;
                validate_action_guards(&ops, bound.map(|a| a.site))?;
                Tail::Return(ops)
            }
            Terminator::Unreachable if dead => Tail::Trap,
            _ => return Err(err("unsupported stored terminator")),
        };
        // Stored dead call sites still enter the closure catalog. None of
        // their body/check instructions is treated as live proof evidence.
        blocks.push(if dead {
            BodyBlock {
                steps: Vec::new(),
                tail: Tail::Trap,
            }
        } else {
            BodyBlock { steps, tail }
        });
    }
    #[cfg(not(any(test, feature = "own-o0-line-model")))]
    let scratch_words = p.scratch;
    #[cfg(any(test, feature = "own-o0-line-model"))]
    let scratch_words = if let Some(line) = line {
        p.scratch.max(line.scratch_words(function)?)
    } else {
        p.scratch
    };
    if locals
        .len()
        .checked_add(scratch_words)
        .is_none_or(|n| n > MAX_FRAME_WORDS)
    {
        return Err(err("local/scratch frame budget"));
    }
    let body = BodyPlan {
        source,
        locals,
        scratch_words,
        result,
        blocks,
    };
    validate_flow(proof, &body)?;
    Ok(body)
}

/// Exact per-function acyclic must-initialization seeded only by its formal
/// parameter homes. A result becomes initialized only after every argument
/// has independently validated in source order. No proof-dead predecessor
/// may manufacture a live initialized local.
fn validate_flow(proof: &VerifiedProgram, body: &BodyPlan<'_>) -> Result<(), String> {
    let n = body.blocks.len();
    let entry = body.source.entry;
    let mut incoming = vec![0usize; n];
    for block in &body.blocks {
        for target in edges(&block.tail) {
            if target >= n {
                return Err(err("flow edge target absent"));
            }
            if !matches!(body.blocks[target].tail, Tail::Trap) {
                incoming[target] += 1;
            }
        }
    }
    if incoming[entry] != 0 || matches!(body.blocks[entry].tail, Tail::Trap) {
        return Err(err("entry dead/cyclic"));
    }
    let mut formal = BTreeSet::new();
    for &param in &body.source.params {
        if param >= body.locals.len() || !formal.insert(param) {
            return Err(err("invalid formal local"));
        }
    }
    let mut queue = VecDeque::from([entry]);
    let mut states = vec![None; n];
    states[entry] = Some(formal);
    let mut visited = 0;
    while let Some(id) = queue.pop_front() {
        let mut initialized = states[id]
            .take()
            .ok_or_else(|| err("missing incoming local state"))?;
        let block = &body.blocks[id];
        let original = &body.source.blocks[id];
        if block.steps.len() != original.statements.len() {
            return Err(err("live step/source count differs"));
        }
        let check = |actions: &[Action], initialized: &mut BTreeSet<usize>| {
            validate_actions(&body.locals, body.scratch_words, actions, initialized)
        };
        visited += 1;
        let mut adjacent = None;
        for (statement, (step, source)) in block.steps.iter().zip(&original.statements).enumerate()
        {
            match (step, source) {
                (
                    WideStep::Checked(site),
                    Statement::Check {
                        id: check_id, kind, ..
                    },
                ) => {
                    if *site
                        != (GuardSite {
                            block: id,
                            statement,
                            id: *check_id,
                            kind: *kind,
                        })
                        || !proof.check_proved(&body.source.name, *check_id)
                    {
                        return Err(err("live check source binding differs"));
                    }
                    adjacent = Some(*site);
                }
                (
                    WideStep::Assign(ops),
                    Statement::Assign {
                        place: Place::Local(local),
                        value,
                    },
                ) => {
                    validate_action_guards(ops, adjacent.take())?;
                    let kind = word(&value.ty)?;
                    if ops.last()
                        != Some(&Action::Store {
                            local: *local,
                            kind,
                        })
                        || check(ops, &mut initialized)? != kind
                    {
                        return Err(err("assignment destination/type differs"));
                    }
                }
                (
                    WideStep::Call {
                        destination,
                        arguments,
                    },
                    Statement::Call { dest, args, .. },
                ) => {
                    adjacent = None;
                    if destination != dest || arguments.len() != args.len() {
                        return Err(err("call source step differs"));
                    }
                    for (ops, arg) in arguments.iter().zip(args) {
                        validate_action_guards(ops, None)?;
                        if check(ops, &mut initialized)? != word(&arg.ty)? {
                            return Err(err("call argument type differs"));
                        }
                    }
                    if *dest >= body.locals.len() {
                        return Err(err("call destination absent"));
                    }
                    initialized.insert(*dest);
                }
                _ => return Err(err("live source step kind differs")),
            }
        }
        match (&block.tail, &original.terminator) {
            (Tail::Return(ops), Terminator::Return(_)) => {
                validate_action_guards(ops, adjacent.take())?;
                if check(ops, &mut initialized)? != body.result {
                    return Err(err("return word kind differs"));
                }
            }
            (
                Tail::Branch { condition, yes, no },
                Terminator::Branch {
                    then_block,
                    else_block,
                    ..
                },
            ) if yes == then_block && no == else_block => {
                validate_action_guards(condition, adjacent.take())?;
                if check(condition, &mut initialized)? != WordKind::Bool {
                    return Err(err("branch not bool"));
                }
            }
            (Tail::Jump(to), Terminator::Goto(next)) if to == next => {}
            _ => return Err(err("live source terminator differs")),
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
                .ok_or_else(|| err("invalid CFG predecessor"))?;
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
        return Err(err("cyclic or disconnected live direct body"));
    }
    Ok(())
}

/// All offsets except start/end are relative to the original linked function
/// start, not an ELF file offset. The independent observer must rebuild its
/// own source guard catalog and compare actual decoded instructions.
#[derive(Debug, Eq, PartialEq)]
pub(super) struct WideFunction {
    pub(super) function: usize,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) frame_bytes: u32,
    pub(super) scratch_words: usize,
    pub(super) staging_words: usize,
    pub(super) block_offsets: Vec<usize>,
    pub(super) check_sites: Vec<CheckSite>,
    pub(super) guards: Vec<GuardEmission>,
    pub(super) trap_offset: Option<usize>,
    pub(super) result: WordKind,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct WideLinkedSite {
    pub(super) caller: usize,
    pub(super) callee: usize,
    pub(super) block: usize,
    pub(super) statement: usize,
    /// CALL opcode offset in combined text (not ELF file offset).
    pub(super) offset: usize,
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct WideDirectEmission {
    pub(super) bytes: Vec<u8>,
    pub(super) entry: usize,
    pub(super) functions: Vec<WideFunction>,
    pub(super) calls: Vec<WideLinkedSite>,
    pub(super) max_depth: usize,
    pub(super) max_chain_bytes: usize,
}

/// Emit per-function exact scalar operations without normalization of
/// arguments or results: canonical full words cross the ABI unchanged.
/// Independent source/decoded ABI trace validation is still required.
pub(super) fn emit_wide_direct(proof: &VerifiedProgram) -> Result<WideDirectEmission, String> {
    emit_ordinary_wide(proof, ScalarTransport::Register6)
}

/// Explicit ordinary main with up to 32 ordered scalar words per call.
/// Retain the whole original graph; never relabel main as an object entry.
pub(super) fn emit_wide_direct_stack32(
    proof: &VerifiedProgram,
) -> Result<WideDirectEmission, String> {
    emit_ordinary_wide(proof, ScalarTransport::Stack32)
}

fn emit_ordinary_wide(
    proof: &VerifiedProgram,
    transport: ScalarTransport,
) -> Result<WideDirectEmission, String> {
    let count = proof.program().functions.len();
    if !(2..=16).contains(&count) {
        return Err(err("expected bounded multi-function original"));
    }
    let bodies = (0..count)
        .map(|id| Ok((id, plan_body(proof, id, transport)?)))
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    let scratch = bodies
        .values()
        .map(|body| body.scratch_words)
        .collect::<Vec<_>>();
    let abi = match transport {
        ScalarTransport::Register6 => WideCallCatalog::from_proof(proof, &scratch)?,
        ScalarTransport::Stack32 => {
            WideCallCatalog::from_proof_transport(proof, &scratch, transport)?
        }
        ScalarTransport::Stack8 => {
            return Err(err("ordinary eight-word transport has no explicit route"));
        }
    };
    let raw = emit_raw(proof, &bodies, &abi, transport)?;
    finish_link(raw, abi.entry())
}

/// Untouched per-function text and retained original source call/check
/// witnesses. Only the exact internally reconstructed plan can create this.
#[derive(Debug)]
pub(super) struct RawWideEmission {
    pub(super) functions: Vec<RelocatableFunction>,
    pub(super) metadata: BTreeMap<usize, WideFunction>,
    pub(super) calls: BTreeMap<(usize, usize), WideLinkedSite>,
    pub(super) max_depth: usize,
    pub(super) max_chain_bytes: usize,
}

#[cfg(any(test, feature = "own-o0-experimental"))]
pub(super) fn emit_selected_wide(
    proof: &VerifiedProgram,
    entry: usize,
) -> Result<RawWideEmission, String> {
    let bodies = selected_ids(proof, entry)?
        .into_iter()
        .map(|id| Ok((id, plan_body(proof, id, ScalarTransport::Register6)?)))
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    let scratch = bodies
        .iter()
        .map(|(&id, body)| (id, body.scratch_words))
        .collect();
    let abi = WideCallCatalog::from_selected_proof(proof, entry, &scratch)?;
    emit_raw(proof, &bodies, &abi, ScalarTransport::Register6)
}

#[cfg(any(test, feature = "own-o0-experimental"))]
pub(super) fn emit_selected_wide_stack8(
    proof: &VerifiedProgram,
    entry: usize,
) -> Result<RawWideEmission, String> {
    let bodies = selected_ids(proof, entry)?
        .into_iter()
        .map(|id| Ok((id, plan_body(proof, id, ScalarTransport::Stack8)?)))
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    let scratch = bodies
        .iter()
        .map(|(&id, body)| (id, body.scratch_words))
        .collect();
    let abi = WideCallCatalog::from_selected_stack8_proof(proof, entry, &scratch)?;
    emit_raw(proof, &bodies, &abi, ScalarTransport::Stack8)
}

#[cfg(any(test, feature = "own-o0-experimental"))]
pub(super) fn emit_selected_wide_stack32(
    proof: &VerifiedProgram,
    entry: usize,
) -> Result<RawWideEmission, String> {
    let bodies = selected_ids(proof, entry)?
        .into_iter()
        .map(|id| Ok((id, plan_body(proof, id, ScalarTransport::Stack32)?)))
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    let scratch = bodies
        .iter()
        .map(|(&id, body)| (id, body.scratch_words))
        .collect();
    let abi = WideCallCatalog::from_selected_stack32_proof(proof, entry, &scratch)?;
    emit_raw(proof, &bodies, &abi, ScalarTransport::Stack32)
}
fn emit_raw(
    proof: &VerifiedProgram,
    bodies: &BTreeMap<usize, BodyPlan<'_>>,
    abi: &WideCallCatalog<'_>,
    transport: ScalarTransport,
) -> Result<RawWideEmission, String> {
    Ok(emit_raw_mode(proof, bodies, abi, transport, None)?.0)
}
#[cfg(any(test, feature = "own-o0-line-model"))]
pub(super) fn emit_line_scalar(
    line: &ScalarLine<'_>,
) -> Result<(RawWideEmission, BTreeMap<usize, ContractEmission>), String> {
    let plan = line.plan();
    let bodies = plan
        .frames
        .keys()
        .map(|&id| {
            Ok((
                id,
                plan_body_mode(plan.ordinary, id, ScalarTransport::Register6, Some(line))?,
            ))
        })
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    let scratch = bodies
        .iter()
        .map(|(&id, b)| (id, b.scratch_words))
        .collect();
    let abi = WideCallCatalog::from_line(line, &scratch)?;
    emit_raw_mode(
        plan.ordinary,
        &bodies,
        &abi,
        ScalarTransport::Register6,
        Some(line),
    )
}
fn emit_raw_mode(
    proof: &VerifiedProgram,
    bodies: &BTreeMap<usize, BodyPlan<'_>>,
    abi: &WideCallCatalog<'_>,
    transport: ScalarTransport,
    #[cfg(any(test, feature = "own-o0-line-model"))] line: Option<&ScalarLine<'_>>,
    #[cfg(not(any(test, feature = "own-o0-line-model")))] line: Option<&()>,
) -> Result<(RawWideEmission, BTreeMap<usize, ContractEmission>), String> {
    if line.is_some() && transport != ScalarTransport::Register6 {
        return Err(err("line emitter retains original six-word transport"));
    }
    if !std::ptr::eq(abi.proof(), proof) {
        return Err(err("ABI original proof differs"));
    }
    let mut relocatable = Vec::new();
    let mut metadata = BTreeMap::new();
    let mut local_sites = BTreeMap::new();
    #[cfg(not(any(test, feature = "own-o0-line-model")))]
    if line.is_some() {
        return Err(err("line mode requires explicit model feature"));
    }
    #[cfg(not(any(test, feature = "own-o0-line-model")))]
    let contracts = BTreeMap::new();
    #[cfg(any(test, feature = "own-o0-line-model"))]
    let mut contracts = BTreeMap::new();
    for (&id, body) in bodies {
        let frame = abi.frame(id).ok_or_else(|| err("exact frame absent"))?;
        if !std::ptr::eq(frame.source(), body.source)
            || frame.local_words() != body.locals.len()
            || frame.scratch_words() != body.scratch_words
            || frame.result() != body.result
        {
            return Err(err("exact ABI frame/body differ"));
        }
        let mut emit = Emitter::dense_for_transport(
            proof,
            &body.source.name,
            &body.locals,
            body.scratch_words,
            frame.layout(),
            transport,
        )?;
        let labels = (0..body.blocks.len())
            .map(|_| emit.a.new_label().map_err(asm_err))
            .collect::<Result<Vec<_>, _>>()?;
        emit.a.prologue(frame.layout()).map_err(asm_err)?;
        for (i, parameter) in frame.parameters().iter().enumerate() {
            if parameter.position != i
                || body.source.params.get(i) != Some(&parameter.local)
                || body.locals.get(parameter.local) != Some(&parameter.kind)
                || frame.local(parameter.local)? != parameter.received_in
            {
                return Err(err("parameter role differs"));
            }
            let register = if transport.limit() > 6 && i >= 6 {
                // Preserve original exact 7/8 ingress bytes; the separate
                // selected scalar32 capability covers only original formal positions.
                if i < 8 {
                    emit.a.load_external_stack_word(i).map_err(asm_err)?;
                } else {
                    #[cfg(any(test, feature = "own-o0-experimental"))]
                    emit.a
                        .load_internal_wide_stack_word(i, frame.parameters().len())
                        .map_err(asm_err)?;
                    #[cfg(not(any(test, feature = "own-o0-experimental")))]
                    return Err(err("stack32 only private original proof route"));
                }
                Register::Rax
            } else {
                Register::sysv_argument(i).map_err(asm_err)?
            };
            emit.a
                .store(parameter.received_in, register)
                .map_err(asm_err)?;
        }
        #[cfg(any(test, feature = "own-o0-line-model"))]
        if let Some(line) = line {
            let guard = guard_entry(&mut emit, line, id, frame)?;
            if guard.function != id
                || guard.end != emit.a.position()
                || contracts.insert(id, guard).is_some()
            {
                return Err(err("line ingress source guard extent differs"));
            }
        }
        emit.a.jmp(labels[body.source.entry]).map_err(asm_err)?;
        let mut block_offsets = Vec::new();
        for (block_id, block) in body.blocks.iter().enumerate() {
            emit.a.bind(labels[block_id]).map_err(asm_err)?;
            block_offsets.push(emit.a.position());
            let mut adjacent = None;
            for (statement, step) in block.steps.iter().enumerate() {
                match step {
                    WideStep::Checked(site) => {
                        if site.block != block_id
                            || site.statement != statement
                            || !proof.check_proved(&body.source.name, site.id)
                        {
                            return Err(err("emission check not bound to exact function/site"));
                        }
                        adjacent = Some(*site);
                        emit.check_sites.push(CheckSite {
                            site: *site,
                            offset: emit.a.position(),
                        });
                    }
                    WideStep::Assign(actions) => emit.actions(actions, adjacent.take())?,
                    WideStep::Call {
                        destination,
                        arguments,
                    } => {
                        adjacent = None;
                        let site = abi
                            .sites()
                            .iter()
                            .find(|site| {
                                site.caller == id
                                    && site.call.block == block_id
                                    && site.call.statement == statement
                            })
                            .ok_or_else(|| err("exact original call site absent"))?;
                        let call = &site.call;
                        let Some(Statement::Call {
                            dest,
                            function,
                            args,
                        }) = body.source.blocks[block_id].statements.get(statement)
                        else {
                            return Err(err("exact source call statement absent"));
                        };
                        let callee = abi
                            .frame(site.callee)
                            .ok_or_else(|| err("callee frame absent"))?;
                        if !std::ptr::eq(call.caller, body.source)
                            || !std::ptr::eq(call.callee, callee.source())
                            || function != &callee.source().name
                            || dest != destination
                            || call.destination != *destination
                            || call.result_slot != frame.local(*destination)?
                            || body.locals.get(*destination) != Some(&call.result)
                            || call.arguments.len() != args.len()
                            || arguments.len() != args.len()
                        {
                            return Err(err("exact source call/ABI binding differs"));
                        }
                        // Each argument completes in its own scratch space
                        // before staging; no register argument is installed
                        // until all original argument evaluations are done.
                        for (i, (arg, actions)) in call.arguments.iter().zip(arguments).enumerate()
                        {
                            if arg.position != i
                                || !std::ptr::eq(arg.actual, &args[i])
                                || word(&arg.actual.ty)? != arg.kind
                                || frame.staging(i)? != arg.staged_in
                                || callee.source().params.get(i) != Some(&arg.formal)
                                || callee.local(arg.formal)? != arg.received_in
                            {
                                return Err(err("typed call argument role differs"));
                            }
                            emit.actions(actions, None)?;
                            emit.a
                                .store(arg.staged_in, Register::Rax)
                                .map_err(asm_err)?;
                        }
                        // Transport the staged stack arguments before
                        // loading register arguments. No RSP adjustment.
                        if transport.limit() > 6 {
                            for (i, arg) in call.arguments.iter().enumerate().skip(6) {
                                emit.a.load(Register::Rax, arg.staged_in).map_err(asm_err)?;
                                emit.a
                                    .store(frame.outgoing(i)?, Register::Rax)
                                    .map_err(asm_err)?;
                            }
                        }
                        for (i, arg) in call.arguments.iter().enumerate().take(6) {
                            emit.a
                                .load(Register::sysv_argument(i).map_err(asm_err)?, arg.staged_in)
                                .map_err(asm_err)?;
                        }
                        let target = FunctionId::new(site.callee);
                        let relocated = emit.a.call_local(target).map_err(asm_err)?;
                        if relocated.target != target
                            || relocated.opcode_offset.checked_add(5)
                                != Some(relocated.return_offset)
                        {
                            return Err(err("linked call relocation witness differs"));
                        }
                        // Immediate full-word destination store; no repair
                        // or truncation can hide a noncanonical return.
                        emit.a
                            .store(call.result_slot, Register::Rax)
                            .map_err(asm_err)?;
                        let witness = WideLinkedSite {
                            caller: id,
                            callee: site.callee,
                            block: block_id,
                            statement,
                            offset: relocated.opcode_offset,
                        };
                        if local_sites
                            .insert((id, relocated.opcode_offset), witness)
                            .is_some()
                        {
                            return Err(err("duplicate exact local call witness"));
                        }
                    }
                }
            }
            match &block.tail {
                Tail::Return(ops) => {
                    emit.actions(ops, adjacent.take())?;
                    emit.a.epilogue().map_err(asm_err)?;
                }
                Tail::Jump(to) => emit.a.jmp(labels[*to]).map_err(asm_err)?,
                Tail::Branch { condition, yes, no } => {
                    emit.actions(condition, adjacent.take())?;
                    emit.a.test(Register::Rax, Register::Rax).map_err(asm_err)?;
                    emit.a.jcc(Condition::Ne, labels[*yes]).map_err(asm_err)?;
                    emit.a.jmp(labels[*no]).map_err(asm_err)?;
                }
                Tail::Trap => {
                    if !proof.block_unreachable(&body.source.name, block_id) {
                        return Err(err("dead trap source not proved"));
                    }
                    emit.a.trap().map_err(asm_err)?;
                }
            }
        }
        let trap_offset = if let Some(trap) = emit.trap {
            let offset = emit.a.position();
            emit.a.bind(trap).map_err(asm_err)?;
            emit.a.trap().map_err(asm_err)?;
            Some(offset)
        } else {
            None
        };
        let extent = emit.a.position();
        let function = WideFunction {
            function: id,
            start: 0,
            end: extent,
            frame_bytes: frame.layout().frame_bytes(),
            scratch_words: frame.scratch_words(),
            staging_words: frame.staging_words(),
            block_offsets,
            check_sites: emit.check_sites,
            guards: emit.guards,
            trap_offset,
            result: frame.result(),
        };
        if metadata.insert(id, function).is_some() {
            return Err(err("duplicate function metadata"));
        }
        relocatable.push(
            emit.a
                .finish_relocatable(FunctionId::new(id))
                .map_err(asm_err)?,
        );
    }
    let expected_live = abi
        .sites()
        .iter()
        .filter(|site| !proof.block_unreachable(&site.call.caller.name, site.call.block))
        .count();
    if local_sites.len() != expected_live {
        return Err(err("live/dead source call count differs"));
    }
    Ok((
        RawWideEmission {
            functions: relocatable,
            metadata,
            calls: local_sites,
            max_depth: abi.max_depth(),
            max_chain_bytes: abi.max_chain_bytes(),
        },
        contracts,
    ))
}

pub(super) fn finish_link(
    raw: RawWideEmission,
    entry: usize,
) -> Result<WideDirectEmission, String> {
    let RawWideEmission {
        functions: relocatable,
        mut metadata,
        calls: mut local_sites,
        max_depth,
        max_chain_bytes,
    } = raw;
    let (bytes, ranges, linked_sites) = link_functions(relocatable, FunctionId::new(entry))
        .map_err(asm_err)?
        .into_parts();
    let mut functions = Vec::new();
    for range in ranges {
        let mut function = metadata
            .remove(&range.function.index())
            .ok_or_else(|| err("linked function metadata absent"))?;
        if range.end.checked_sub(range.start) != Some(function.end)
            || function.frame_bytes != range.frame_bytes
        {
            return Err(err("linked function extent differs"));
        }
        function.start = range.start;
        function.end = range.end;
        functions.push(function);
    }
    let mut calls = Vec::new();
    for linked in linked_sites {
        let mut witness = local_sites
            .remove(&(linked.caller.index(), linked.local_opcode_offset))
            .ok_or_else(|| err("linked site metadata absent"))?;
        if witness.callee != linked.target.index()
            || linked.opcode_offset.checked_add(5) != Some(linked.return_offset)
            || linked.local_opcode_offset.checked_add(5) != Some(linked.local_return_offset)
        {
            return Err(err("exact linked site differs"));
        }
        witness.offset = linked.opcode_offset;
        calls.push(witness);
    }
    if !local_sites.is_empty() || !metadata.is_empty() {
        return Err(err("unlinked source witnesses"));
    }
    Ok(WideDirectEmission {
        bytes,
        entry,
        functions,
        calls,
        max_depth,
        max_chain_bytes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn proof(source: &str) -> VerifiedProgram {
        let ast = rable_syntax::parse(source).unwrap();
        let mir = rable_mir::lower(&ast).unwrap();
        rable_logic::verify(&mir).verified.unwrap()
    }

    fn model(proof: &VerifiedProgram, emission: &WideDirectEmission, want: u64) {
        let image =
            super::super::image(&super::super::Text::new(emission.bytes.clone(), 0).unwrap())
                .unwrap();
        let outcome = rable_semantics::execute(proof.program(), "main", &[], 100_000);
        let actual = rable_semantics::model_linux_elf(&image, 100_000).unwrap();
        rable_semantics::compare_model_return(&outcome, &actual).unwrap();
        assert_eq!((actual.exit_arg, actual.exit), (want, want as u8));
    }

    #[test]
    fn original_wide_call_signed_boolean_unsigned_words_without_repair() {
        let p = proof(
            "#[verified] #[total] fn identity(x:i8, yes:bool, other:u16)->i8 ensures{result==x}{return x;} #[verified] #[total] fn main()->i8 ensures{result==-1}{let x:i8=-1;let u:u16=65535;return identity(x,true,u);}",
        );
        let e = emit_wide_direct(&p).unwrap();
        assert_eq!(e.functions[0].function, e.entry);
        assert_eq!(e.functions[0].start, 0);
        assert_eq!(e.calls.len(), 1);
        assert_eq!(e.max_depth, 2);
        assert_eq!(e, emit_wide_direct(&p).unwrap());
        model(&p, &e, u64::MAX);
    }

    #[test]
    fn per_function_checked_width_guards_and_nested_call_linkage() {
        let p = proof(
            "#[verified] #[total] fn shift(x:i8)->i8 ensures{result==x>>1}{let c:u64=1;return x>>c;} #[verified] #[total] fn helper(x:i8)->i8 ensures{result==x>>1}{return shift(x);} #[verified] #[total] fn main()->i8 ensures{result==-4}{let x:i8=-8;return helper(x);}",
        );
        let e = emit_wide_direct(&p).unwrap();
        assert_eq!(e.max_depth, 3);
        assert_eq!(e.calls.len(), 2);
        let shift = e
            .functions
            .iter()
            .find(|f| p.program().functions[f.function].name == "shift")
            .unwrap();
        assert!(shift.guards.iter().any(|g| g.machine_guard));
        assert!(shift.trap_offset.is_some());
        assert!(
            shift
                .check_sites
                .iter()
                .all(|s| p.check_proved("shift", s.site.id))
        );
        model(&p, &e, (-4i64) as u64);
    }

    #[test]
    fn no_single_or_disconnected_source_is_admitted_by_direct_width() {
        let single = proof("#[verified] #[total] fn main()->i8 ensures{result==42}{return 42;}");
        assert!(emit_wide_direct(&single).is_err());
        let extra = proof(
            "#[verified] #[total] fn unused()->u8 ensures{result==1}{return 1;} #[verified] #[total] fn main()->u8 ensures{result==42}{return 42;}",
        );
        assert!(emit_wide_direct(&extra).is_err());
    }
}
