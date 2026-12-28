//! Independent opt-in observation of private O0 ranked source loops. Reuses
//! the exact width guard decoder and ordinary CPU, never an emitter trace.
use super::o0_width::{WidthGuardPlan, check_closed_o0_width_guards};
use super::{
    Cpu, ElfObservation, Flags, Image, Instruction, K, M, R, Reg, STACK_LOW, STACK_TOP, err,
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum O0LoopEdgeKind {
    Jump,
    BranchTrue,
    BranchFalse,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct O0LoopEdge {
    pub from: usize,
    pub to: usize,
    pub offset: usize,
    pub kind: O0LoopEdgeKind,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct O0LoopMachinePlan {
    pub width: WidthGuardPlan,
    pub entry: usize,
    pub dead: Vec<usize>,
    pub edges: Vec<O0LoopEdge>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum O0LoopEvent {
    Enter {
        block: usize,
    },
    Edge {
        from: usize,
        to: usize,
        kind: O0LoopEdgeKind,
    },
    Return {
        block: usize,
        word: u64,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct O0LoopObservation {
    pub elf: ElfObservation,
    pub events: Vec<O0LoopEvent>,
}
const BASE: u64 = 0x400000 + 176;
const BODY: u64 = BASE + 17;
const EVENT_LIMIT: usize = 200_000;

struct Catalog {
    code: BTreeMap<u64, Instruction>,
    edges: BTreeMap<u64, O0LoopEdge>,
    ranges: Vec<(u64, u64)>,
    dead: BTreeSet<usize>,
    entry_jump: u64,
}
fn raw(bytes: &[u8], pc: u64, n: usize) -> Result<&[u8], String> {
    let at = usize::try_from(pc.checked_sub(0x400000).ok_or("loop PC before image")?)
        .map_err(|_| "loop PC overflow")?;
    bytes
        .get(
            at..at
                .checked_add(n)
                .ok_or("loop instruction extent overflow")?,
        )
        .ok_or("loop instruction outside image".into())
}
fn branch(i: &Instruction) -> bool {
    matches!(
        i.mnemonic(),
        M::Jmp | M::Jb | M::Jae | M::Je | M::Jne | M::Jbe | M::Ja | M::Jl | M::Jge | M::Jle | M::Jg
    )
}
fn catalog(bytes: &[u8], image: &Image<'_>, plan: &O0LoopMachinePlan) -> Result<Catalog, String> {
    check_closed_o0_width_guards(bytes, &plan.width)?;
    let total = bytes.len() - 193;
    let offsets = &plan.width.block_offsets;
    if !(1..=256).contains(&offsets.len())
        || plan.entry >= offsets.len()
        || plan.edges.len() > offsets.len() * 2
        || offsets.windows(2).any(|p| p[0] >= p[1])
        || offsets
            .last()
            .is_none_or(|&n| n >= plan.width.trap_offset.unwrap_or(total))
    {
        return err("loop block/catalog extent differs");
    }
    let dead = plan.dead.iter().copied().collect::<BTreeSet<_>>();
    if dead.len() != plan.dead.len()
        || dead.iter().any(|&b| b >= offsets.len())
        || dead.contains(&plan.entry)
    {
        return err("loop proof-dead block catalog differs");
    }
    let end = plan.width.trap_offset.unwrap_or(total);
    let ranges = offsets
        .iter()
        .enumerate()
        .map(|(i, &at)| {
            (
                BODY + at as u64,
                BODY + offsets.get(i + 1).copied().unwrap_or(end) as u64,
            )
        })
        .collect::<Vec<_>>();
    let mut code = BTreeMap::new();
    let mut pc = BODY;
    while pc < BODY + total as u64 {
        let i = image.instr(pc)?;
        if i.next_ip() <= pc || i.next_ip() > BODY + total as u64 || code.insert(pc, i).is_some() {
            return err("loop nonexact decoded instruction extent");
        }
        pc = i.next_ip();
    }
    let entry_jump = BODY + if plan.width.frame_bytes == 0 { 4 } else { 11 };
    let entry = code
        .get(&entry_jump)
        .ok_or("loop synthetic entry jump absent")?;
    if entry.mnemonic() != M::Jmp
        || entry.len() != 5
        || raw(bytes, entry_jump, 1)? != [0xe9]
        || Cpu::target(entry)? != ranges[plan.entry].0
        || entry.next_ip() != ranges[0].0
    {
        return err("loop synthetic entry target differs");
    }
    let mut edges = BTreeMap::new();
    let mut grouped = vec![vec![]; ranges.len()];
    let mut names = BTreeSet::new();
    for &edge in &plan.edges {
        if edge.from >= ranges.len()
            || edge.to >= ranges.len()
            || dead.contains(&edge.from)
            || !names.insert((edge.from, edge.kind))
            || edge.offset >= total
        {
            return err("loop extra/duplicate/dead source edge");
        }
        let pc = BODY + edge.offset as u64;
        let (lo, hi) = ranges[edge.from];
        let i = code
            .get(&pc)
            .ok_or("loop edge not decoded instruction start")?;
        let opcode = match edge.kind {
            O0LoopEdgeKind::BranchTrue => (&[0x0f, 0x85][..], M::Jne, 6),
            _ => (&[0xe9][..], M::Jmp, 5),
        };
        if pc < lo
            || i.next_ip() > hi
            || i.mnemonic() != opcode.1
            || i.len() != opcode.2
            || raw(bytes, pc, opcode.0.len())? != opcode.0
            || Cpu::target(i)? != ranges[edge.to].0
            || edges.insert(pc, edge).is_some()
        {
            return err("loop exact source edge opcode/target differs");
        }
        grouped[edge.from].push((pc, i, edge.kind));
    }
    for (id, &(lo, hi)) in ranges.iter().enumerate() {
        let g = &mut grouped[id];
        g.sort_by_key(|e| e.0);
        if dead.contains(&id) {
            if hi - lo != 2 || raw(bytes, lo, 2)? != [0x0f, 0x0b] || !g.is_empty() {
                return err("loop proof-dead block not exact trap");
            }
            continue;
        }
        match g.as_slice() {
            [] => {
                if hi < lo + 5
                    || raw(bytes, hi - 5, 5)? != [0x48, 0x89, 0xec, 0x5d, 0xc3]
                    || !code.contains_key(&(hi - 5))
                    || !code.contains_key(&(hi - 2))
                    || !code.contains_key(&(hi - 1))
                {
                    return err("loop live return tail not exact epilogue");
                }
            }
            [(_, i, O0LoopEdgeKind::Jump)] if i.next_ip() == hi => {}
            [
                (pc, yes, O0LoopEdgeKind::BranchTrue),
                (no_pc, no, O0LoopEdgeKind::BranchFalse),
            ] => {
                let (_, test) = code
                    .range(..*pc)
                    .next_back()
                    .ok_or("loop source test absent")?;
                if test.ip() < lo
                    || test.next_ip() != *pc
                    || test.mnemonic() != M::Test
                    || test.op0_kind() != K::Register
                    || test.op1_kind() != K::Register
                    || test.op0_register() != R::RAX
                    || test.op1_register() != R::RAX
                    || yes.next_ip() != *no_pc
                    || no.next_ip() != hi
                {
                    return err("loop true/false source test or adjacent tail differs");
                }
            }
            _ => return err("loop incorrect source terminator edge shape"),
        }
    }
    for (&pc, i) in &code {
        if branch(i) && pc != entry_jump && !edges.contains_key(&pc) {
            // Width guards have already been independently authenticated,
            // including exact signed-divisor local skip and trap branches.
            if !plan
                .width
                .guards
                .iter()
                .any(|g| pc >= BODY + g.start as u64 && i.next_ip() <= BODY + g.end as u64)
            {
                return err("loop unexpected machine branch outside source/guard catalog");
            }
        }
    }
    Ok(Catalog {
        code,
        edges,
        ranges,
        dead,
        entry_jump,
    })
}
fn record(events: &mut Vec<O0LoopEvent>, e: O0LoopEvent) -> Result<(), String> {
    if events.len() >= EVENT_LIMIT {
        return err("loop trace budget exhausted (inconclusive)");
    }
    events.push(e);
    Ok(())
}
fn enter(events: &mut Vec<O0LoopEvent>, cat: &Catalog, id: usize, ip: u64) -> Result<(), String> {
    if cat.dead.contains(&id) || cat.ranges.get(id).is_none_or(|&(lo, _)| ip != lo) {
        return err("loop actual execution entered wrong or proof-dead block");
    }
    record(events, O0LoopEvent::Enter { block: id })
}

/// Actual decoded ordered block/edge trace. Both source and machine must
/// complete within independently supplied fixed bounds; ranking never
/// supplies fuel or a numerical trip limit. No generated process runs.
#[doc(hidden)]
pub fn model_closed_o0_loop_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &O0LoopMachinePlan,
) -> Result<O0LoopObservation, String> {
    if fuel > 1_000_000 {
        return err("loop instruction fuel bound (inconclusive)");
    }
    let image = Image::new(bytes, None)?;
    let cat = catalog(bytes, &image, plan)?;
    if image.entry != BASE {
        return err("loop image entry differs");
    }
    let mut cpu = Cpu {
        r: [Reg::default(); 16],
        stack: BTreeMap::new(),
        file_fold_window: None,
        mini_stack: None,
        fixture_result: None,
        repeated_state_slot: None,
        resource_frames: vec![],
        memory: None,
        stdio: None,
        stream: None,
        bulk: None,
        file: None,
        xmm: [None; 16],
        flags: Flags::default(),
        ip: image.entry,
        image,
    };
    cpu.setreg(R::RSP, STACK_TOP)?;
    for r in [R::RBP, R::RBX, R::R12, R::R13, R::R14, R::R15] {
        cpu.setreg(r, 0)?;
    }
    let mut events = vec![];
    let mut active = None;
    let mut pending_false = None;
    let mut returned = None;
    for step in 0..fuel {
        let pc = cpu.ip;
        if pc >= BASE && pc < BODY {
            let i = cpu.image.instr(pc)?;
            if pc == BASE && step == 0 {
                if cpu.step(&i)?.is_some()
                    || cpu.ip != BODY
                    || cpu.reg(R::RSP)? != STACK_TOP - 8
                    || cpu.mem(STACK_TOP - 8, 8)? != BASE + 5
                {
                    return err("loop actual startup call ABI differs");
                }
            } else if matches!(pc,p if p==BASE+5||p==BASE+8||p==BASE+13)
                && returned.is_some()
                && active.is_none()
            {
                if let Some(full) = cpu.step(&i)? {
                    if pc != BASE + 13 || Some(full) != returned || cpu.reg(R::RSP)? != STACK_TOP {
                        return err("loop actual sole startup exit differs");
                    }
                    return Ok(O0LoopObservation {
                        elf: ElfObservation {
                            exit: full as u8,
                            exit_arg: full,
                            instructions: step + 1,
                        },
                        events,
                    });
                }
            } else {
                return err("loop unexpected startup execution");
            }
        } else {
            let i = *cat
                .code
                .get(&pc)
                .ok_or("loop actual PC not decoded boundary")?;
            if let Some(id) = active {
                let (lo, hi) = cat.ranges[id];
                if pc < lo || pc >= hi {
                    return err("loop actual PC escaped active source block");
                }
                if let Some(expected_pc) = pending_false {
                    if pc != expected_pc {
                        return err("loop false branch continuation differs");
                    }
                }
                if let Some(&edge) = cat.edges.get(&pc) {
                    if edge.from != id {
                        return err("loop actual edge not in active source block");
                    }
                    if edge.kind == O0LoopEdgeKind::BranchFalse && pending_false != Some(pc) {
                        return err("loop false edge without actual non-taken JNE");
                    }
                    if edge.kind != O0LoopEdgeKind::BranchFalse && pending_false.is_some() {
                        return err("loop pending false edge skipped");
                    }
                    if cpu.step(&i)?.is_some() {
                        return err("loop exit within source edge");
                    }
                    if edge.kind == O0LoopEdgeKind::BranchTrue && cpu.ip == i.next_ip() {
                        pending_false = Some(cpu.ip);
                    } else {
                        pending_false = None;
                        record(
                            &mut events,
                            O0LoopEvent::Edge {
                                from: edge.from,
                                to: edge.to,
                                kind: edge.kind,
                            },
                        )?;
                        enter(&mut events, &cat, edge.to, cpu.ip)?;
                        active = Some(edge.to);
                    }
                } else if i.mnemonic() == M::Ret {
                    if pending_false.is_some()
                        || cpu.reg(R::RSP)? != STACK_TOP - 8
                        || cpu.mem(STACK_TOP - 8, 8)? != BASE + 5
                        || cpu.reg(R::RBP)? != 0
                    {
                        return err("loop actual original stack return differs");
                    }
                    let word = cpu.reg(R::RAX)?;
                    if cpu.step(&i)?.is_some()
                        || cpu.ip != BASE + 5
                        || cpu.reg(R::RSP)? != STACK_TOP
                    {
                        return err("loop actual return continuation differs");
                    }
                    active = None;
                    returned = Some(word);
                    record(&mut events, O0LoopEvent::Return { block: id, word })?;
                } else {
                    if pending_false.is_some() {
                        return err("loop missing actual false source edge");
                    }
                    if cpu
                        .step(&i)
                        .map_err(|why| format!("loop actual block {id} at {pc:#x}: {why}"))?
                        .is_some()
                    {
                        return err("loop unexpected body exit");
                    }
                    if cpu.ip < lo || cpu.ip >= hi {
                        return err("loop unbound machine block transition");
                    }
                }
            } else if returned.is_none() && pc <= cat.entry_jump {
                if cpu.step(&i)?.is_some() {
                    return err("loop exit in prologue");
                }
                if pc == cat.entry_jump {
                    enter(&mut events, &cat, plan.entry, cpu.ip)?;
                    active = Some(plan.entry);
                }
            } else {
                return err("loop actual inactive ordinary instruction");
            }
        }
        if !(STACK_LOW..=STACK_TOP).contains(&cpu.reg(R::RSP)?) {
            return err("loop actual stack extent differs");
        }
    }
    err("loop actual machine fuel exhausted (inconclusive)")
}
