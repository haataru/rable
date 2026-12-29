//! Exact private Copy-frame observations; no process execution.
use super::o0_width::{WidthGuardPlan, check_width_with_dispatch_traps};
use super::{Cpu, ElfObservation, Flags, Image, Instruction, K, M, R, Reg, STACK_TOP, err};
use std::collections::{BTreeMap, BTreeSet};

const BASE: u64 = 0x400000 + 176;
const BODY: u64 = BASE + 17;
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CopyMachineFillKind {
    Copy { from: usize },
    Immediate(u64),
    Scalar { reads: Vec<usize> },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CopyMachineFill {
    pub to: usize,
    pub words: usize,
    pub start: usize,
    pub end: usize,
    pub kind: CopyMachineFillKind,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CopyMachineStage {
    pub id: usize,
    pub start: usize,
    pub end: usize,
    pub commit_end: usize,
    pub words: usize,
    pub dest: Option<usize>,
    pub fills: Vec<CopyMachineFill>,
}
/// Exact local nominal sum payload access witness. The source verifier
/// independently binds the tag, variant and payload slot.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CopySumGuard {
    pub stage: usize,
    pub start: usize,
    pub tag_slot: usize,
    pub variant: u64,
    pub payload_slot: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CopyDynamicArm {
    pub index: usize,
    pub first_word: usize,
    pub condition_start: usize,
    pub copy_start: usize,
    pub copy_end: usize,
    pub branch_end: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CopyDynamicStage {
    pub id: usize,
    pub index_word: usize,
    pub signed: bool,
    pub read: bool,
    pub guard_start: usize,
    pub guard_end: usize,
    pub end: usize,
    pub arms: Vec<CopyDynamicArm>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CopyMachineTail {
    Jump(usize),
    Branch(usize, usize),
    Return,
    Dead,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CopyMachineBlock {
    pub stages: Vec<CopyMachineStage>,
    pub tail: CopyMachineTail,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CopyMachinePlan {
    pub width: WidthGuardPlan,
    pub entry: usize,
    pub local_words: usize,
    pub stage_words: usize,
    pub scalar_words: usize,
    pub blocks: Vec<CopyMachineBlock>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CopyMachineEvent {
    Enter(usize),
    Selected {
        id: usize,
        index: usize,
    },
    Stage {
        id: usize,
        before: Vec<Option<u64>>,
        rhs: Vec<u64>,
        after: Vec<Option<u64>>,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CopyMachineObservation {
    pub elf: ElfObservation,
    pub events: Vec<CopyMachineEvent>,
}
fn lane(i: &Instruction) -> Result<Option<(bool, usize)>, String> {
    let write = i.op0_kind() == K::Memory;
    if !write && i.op1_kind() != K::Memory {
        return Ok(None);
    }
    let off = i.memory_displacement64() as i64;
    if i.mnemonic() != M::Mov
        || i.memory_base() != R::RBP
        || i.memory_index() != R::None
        || i.memory_size().size() != 8
        || off >= 0
        || off % 8 != 0
    {
        return err("Copy explicit memory outside canonical frame slot");
    }
    Ok(Some((
        write,
        usize::try_from(off.unsigned_abs() / 8 - 1).map_err(|_| "Copy slot index")?,
    )))
}
fn load_store(i: &Instruction, write: bool, slot: usize) -> Result<(), String> {
    if lane(i)? != Some((write, slot))
        || i.len() != 7
        || i.op_register(if write { 1 } else { 0 }) != R::RAX
    {
        return err("Copy actual lane access differs");
    }
    Ok(())
}
fn region(
    code: &BTreeMap<usize, Instruction>,
    start: usize,
    end: usize,
) -> Result<Vec<Instruction>, String> {
    if start > end || !code.contains_key(&start) || !code.contains_key(&end) {
        return err("Copy region not decoded boundary");
    }
    let ins = code.range(start..end).map(|(_, i)| *i).collect::<Vec<_>>();
    if ins.last().is_some_and(|i| i.next_ip() != BODY + end as u64) {
        return err("Copy region ends inside instruction");
    }
    Ok(ins)
}
fn mov_rax(i: &Instruction, word: u64) -> bool {
    i.mnemonic() == M::Mov
        && i.len() == 10
        && i.op0_register() == R::RAX
        && i.op1_kind() == K::Immediate64
        && i.immediate64() == word
}
fn cmp_index(i: &Instruction) -> bool {
    i.mnemonic() == M::Cmp
        && i.len() == 3
        && i.op0_register() == R::RCX
        && i.op1_register() == R::RAX
}
fn check_dispatch(
    code: &BTreeMap<usize, Instruction>,
    plan: &CopyMachinePlan,
    stage: &CopyMachineStage,
    d: &CopyDynamicStage,
) -> Result<Vec<usize>, String> {
    let trap = plan
        .width
        .trap_offset
        .ok_or("dynamic Copy shared trap absent")?;
    if !(1..=32).contains(&d.arms.len())
        || d.index_word >= plan.local_words
        || d.guard_start >= d.guard_end
        || d.guard_end >= d.end
        || d.end > stage.commit_end
    {
        return err("dynamic Copy region geometry");
    }
    if d.read {
        if stage.start != d.guard_start || stage.dest.is_none() || stage.end != d.end {
            return err("dynamic read exact stage geometry");
        }
    } else if stage.end != d.guard_start || stage.commit_end != d.end {
        return err("dynamic write exact stage geometry");
    }
    let guard = region(code, d.guard_start, d.guard_end)?;
    if guard.len() != if d.signed { 7 } else { 4 } {
        return err("dynamic Copy guard instruction count");
    }
    let index = &guard[0];
    if lane(index)? != Some((false, d.index_word))
        || index.len() != 7
        || index.op0_register() != R::RCX
    {
        return err("dynamic Copy full original index load differs");
    }
    let mut traps = vec![];
    let u = if d.signed {
        if !mov_rax(&guard[1], 0)
            || !cmp_index(&guard[2])
            || guard[3].mnemonic() != M::Jl
            || guard[3].len() != 6
            || Cpu::target(&guard[3])? != BODY + trap as u64
        {
            return err("dynamic Copy signed nonnegative guard differs");
        }
        traps.push((guard[3].ip() - BODY) as usize);
        4
    } else {
        1
    };
    if !mov_rax(&guard[u], d.arms.len() as u64)
        || !cmp_index(&guard[u + 1])
        || guard[u + 2].mnemonic() != M::Jae
        || guard[u + 2].len() != 6
        || Cpu::target(&guard[u + 2])? != BODY + trap as u64
    {
        return err("dynamic Copy full unsigned upper guard differs");
    }
    traps.push((guard[u + 2].ip() - BODY) as usize);
    let mut at = d.guard_end;
    for (n, arm) in d.arms.iter().enumerate() {
        if arm.index != n
            || arm.condition_start != at
            || arm.condition_start >= arm.copy_start
            || arm.copy_start > arm.copy_end
            || arm.copy_end >= arm.branch_end
            || arm.branch_end >= d.end
            || arm
                .first_word
                .checked_add(stage.words)
                .is_none_or(|x| x > plan.local_words)
        {
            return err("dynamic Copy constant arm extent");
        }
        let cond = region(code, arm.condition_start, arm.copy_start)?;
        if cond.len() != 3
            || !mov_rax(&cond[0], n as u64)
            || !cmp_index(&cond[1])
            || cond[2].mnemonic() != M::Jne
            || cond[2].len() != 6
            || Cpu::target(&cond[2])? != BODY + arm.branch_end as u64
        {
            return err("dynamic Copy equality arm/next target differs");
        }
        let copy = region(code, arm.copy_start, arm.copy_end)?;
        if copy.len() != 2 * stage.words {
            return err("dynamic Copy selected lane count differs");
        }
        for (i, pair) in copy.as_chunks::<2>().0.iter().enumerate() {
            let (src, dst) = if d.read {
                (arm.first_word + i, plan.local_words + i)
            } else {
                (plan.local_words + i, arm.first_word + i)
            };
            load_store(&pair[0], false, src)?;
            load_store(&pair[1], true, dst)?;
        }
        let branch = region(code, arm.copy_end, arm.branch_end)?;
        if branch.len() != 1
            || branch[0].mnemonic() != M::Jmp
            || branch[0].len() != 5
            || Cpu::target(&branch[0])? != BODY + d.end as u64
        {
            return err("dynamic Copy selected arm join differs");
        }
        at = arm.branch_end;
    }
    let fail = region(code, at, d.end)?;
    if fail.len() != 1
        || fail[0].mnemonic() != M::Jmp
        || fail[0].len() != 5
        || Cpu::target(&fail[0])? != BODY + trap as u64
    {
        return err("dynamic Copy no-default trap differs");
    }
    traps.push(at);
    Ok(traps)
}
fn run_dispatch(
    cpu: &mut Cpu<'_>,
    steps: &mut u64,
    stage: &CopyMachineStage,
    d: &CopyDynamicStage,
    before: &[Option<u64>],
    step: &impl Fn(&mut Cpu<'_>, &mut u64) -> Result<Option<u64>, String>,
) -> Result<usize, String> {
    if cpu.ip != BODY + d.guard_start as u64 {
        return err("dynamic Copy missing guard start");
    }
    let word = before
        .get(d.index_word)
        .copied()
        .flatten()
        .ok_or("dynamic Copy original index uninitialized")?;
    let index = usize::try_from(word)
        .ok()
        .filter(|&n| n < d.arms.len())
        .ok_or("dynamic Copy original index out of bounds")?;
    if d.signed && (word as i64) < 0 {
        return err("dynamic Copy negative original index");
    }
    for _ in 0..if d.signed { 7 } else { 4 } {
        if step(cpu, steps)?.is_some() {
            return err("dynamic Copy guard unexpectedly exited");
        }
    }
    if cpu.ip != BODY + d.guard_end as u64 || cpu.reg(R::RCX)? != word {
        return err("dynamic Copy actual guard lost full index");
    }
    for arm in &d.arms {
        if cpu.ip != BODY + arm.condition_start as u64 {
            return err("dynamic Copy skipped arm condition");
        }
        for _ in 0..3 {
            if step(cpu, steps)?.is_some() {
                return err("dynamic Copy condition unexpectedly exited");
            }
        }
        if arm.index != index {
            if cpu.ip != BODY + arm.branch_end as u64 {
                return err("dynamic Copy wrong non-selected arm");
            }
            continue;
        }
        if cpu.ip != BODY + arm.copy_start as u64 {
            return err("dynamic Copy chosen arm identity differs");
        }
        if d.read
            && before[arm.first_word..arm.first_word + stage.words]
                .iter()
                .any(Option::is_none)
        {
            return err("dynamic Copy selected uninitialized lane");
        }
        for _ in 0..stage.words * 2 {
            if step(cpu, steps)?.is_some() {
                return err("dynamic Copy lane unexpectedly exited");
            }
        }
        if cpu.ip != BODY + arm.copy_end as u64
            || cpu.reg(R::RCX)? != word
            || step(cpu, steps)?.is_some()
            || cpu.ip != BODY + d.end as u64
        {
            return err("dynamic Copy chosen lane extent/join differs");
        }
        return Ok(index);
    }
    err("dynamic Copy missing selected arm")
}

fn catalog(
    bytes: &[u8],
    image: &Image<'_>,
    plan: &CopyMachinePlan,
    dynamic: &[CopyDynamicStage],
    sum: &[CopySumGuard],
) -> Result<BTreeMap<usize, Instruction>, String> {
    if bytes.len() < 194 || bytes.len() > 1024 * 1024 {
        return err("Copy image extent");
    }
    let total = bytes.len() - 193;
    let used = plan
        .local_words
        .checked_add(plan.stage_words)
        .and_then(|n| n.checked_add(plan.scalar_words))
        .ok_or("Copy bank overflow")?;
    if used > 256
        || used.div_ceil(2) * 16 != plan.width.frame_bytes
        || plan.blocks.len() != plan.width.block_offsets.len()
        || plan.entry >= plan.blocks.len()
        || plan.stage_words > 32
        || plan.width.trap_offset.is_some_and(|at| at >= total)
        || plan
            .width
            .block_offsets
            .iter()
            .any(|&at| at >= plan.width.trap_offset.unwrap_or(total))
        || plan.width.block_offsets.windows(2).any(|p| p[0] >= p[1])
    {
        return err("Copy catalog extent");
    }
    let mut code = BTreeMap::new();
    let mut at = 0;
    while at < total {
        let i = image.instr(BODY + at as u64)?;
        if i.next_ip() <= i.ip() || i.next_ip() > BODY + total as u64 {
            return err("Copy decoded extent differs");
        }
        code.insert(at, i);
        at = usize::try_from(i.next_ip() - BODY).map_err(|_| "Copy instruction extent")?;
    }
    if at != total {
        return err("Copy text incomplete");
    }
    let jump = if plan.width.frame_bytes == 0 { 4 } else { 11 };
    let j = code.get(&jump).ok_or("Copy entry jump absent")?;
    if j.mnemonic() != M::Jmp
        || j.len() != 5
        || Cpu::target(j)? != BODY + plan.width.block_offsets[plan.entry] as u64
        || j.next_ip() != BODY + plan.width.block_offsets[0] as u64
    {
        return err("Copy entry jump differs");
    }
    let stagebase = plan.local_words;
    let scratch = stagebase + plan.stage_words;
    let mut ids = BTreeSet::new();
    let mut used_dispatch = BTreeSet::new();
    let mut trap_branches = vec![];
    let mut used_sum = BTreeSet::new();
    // Bound the opt-in witness by the same source node/guard budget and
    // index it once. A large unrelated guard list must not be rescanned
    // for every scalar fill, and repeated source PCs cannot be authority.
    if sum.len() > 16_384 {
        return err("Copy nominal sum guard budget");
    }
    let mut sum_by_stage = BTreeMap::<usize, BTreeMap<usize, &CopySumGuard>>::new();
    for g in sum {
        if g.start >= total
            || sum_by_stage
                .entry(g.stage)
                .or_default()
                .insert(g.start, g)
                .is_some()
        {
            return err("Copy nominal sum guard identity/extent");
        }
    }
    let target = |n: usize| {
        plan.width
            .block_offsets
            .get(n)
            .map(|&off| BODY + off as u64)
            .ok_or("Copy source edge target absent")
    };
    for (b, block) in plan.blocks.iter().enumerate() {
        let mut cursor = plan.width.block_offsets[b];
        let limit = plan
            .width
            .block_offsets
            .get(b + 1)
            .copied()
            .unwrap_or(plan.width.trap_offset.unwrap_or(total));
        for stage in &block.stages {
            if !ids.insert(stage.id)
                || stage.start != cursor
                || stage.words > plan.stage_words
                || stage.start > stage.end
                || stage.end > stage.commit_end
                || stage.commit_end >= limit
            {
                return err("Copy stage extent/order");
            }
            let dispatch = dynamic.iter().find(|d| d.id == stage.id);
            if let Some(d) = dispatch {
                if !used_dispatch.insert(d.id) {
                    return err("duplicate Copy dispatch");
                }
                trap_branches.extend(check_dispatch(&code, plan, stage, d)?);
            }
            let mut covered = vec![false; stage.words];
            for fill in &stage.fills {
                if fill.start != cursor || fill.end > stage.end {
                    return err("Copy fill extent/order");
                }
                let range = fill.to
                    ..fill
                        .to
                        .checked_add(fill.words)
                        .ok_or("Copy fill overflow")?;
                for x in covered.get_mut(range).ok_or("Copy fill outside stage")? {
                    if std::mem::replace(x, true) {
                        return err("Copy duplicate stage lane");
                    }
                }
                let ins = region(&code, fill.start, fill.end)?;
                match &fill.kind {
                    CopyMachineFillKind::Copy { from } => {
                        if from
                            .checked_add(fill.words)
                            .is_none_or(|n| n > plan.local_words)
                            || ins.len() != 2 * fill.words
                        {
                            return err("Copy fill lane count/source extent");
                        }
                        for (n, pair) in ins.as_chunks::<2>().0.iter().enumerate() {
                            load_store(&pair[0], false, from + n)?;
                            load_store(&pair[1], true, stagebase + fill.to + n)?;
                        }
                    }
                    CopyMachineFillKind::Immediate(bits) => {
                        if fill.words != 1
                            || ins.len() != 2
                            || ins[0].mnemonic() != M::Mov
                            || ins[0].len() != 10
                            || ins[0].op0_register() != R::RAX
                            || ins[0].immediate64() != *bits
                        {
                            return err("Copy literal differs");
                        }
                        load_store(&ins[1], true, stagebase + fill.to)?;
                    }
                    CopyMachineFillKind::Scalar { reads } => {
                        if fill.words != 1 {
                            return err("Copy scalar fill extent");
                        }
                        // This opt-in extension accepts exactly one decoded
                        // tag check and immediately guarded payload read per
                        // witness, within its original scalar fill.
                        for g in sum_by_stage
                            .get(&stage.id)
                            .into_iter()
                            .flat_map(|by_start| {
                                by_start.range(fill.start..fill.end).map(|(_, g)| *g)
                            })
                        {
                            let end = g.start.checked_add(33).ok_or("sum guard extent")?;
                            if end > fill.end
                                || g.tag_slot >= plan.local_words
                                || g.payload_slot >= plan.local_words
                                || g.tag_slot >= g.payload_slot
                                || g.variant > 15
                                || !used_sum.insert(g.start)
                            {
                                return err("sum guard local role or extent");
                            }
                            let a = region(&code, g.start, end)?;
                            if a.len() != 5 {
                                return err("sum guard instruction count");
                            }
                            load_store(&a[0], false, g.tag_slot)?;
                            if a[1].mnemonic() != M::Mov
                                || a[1].len() != 10
                                || a[1].op0_register() != R::RCX
                                || a[1].op1_kind() != K::Immediate64
                                || a[1].immediate64() != g.variant
                                || a[2].mnemonic() != M::Cmp
                                || a[2].len() != 3
                                || a[2].op0_register() != R::RAX
                                || a[2].op1_register() != R::RCX
                                || a[3].mnemonic() != M::Jne
                                || a[3].len() != 6
                                || Cpu::target(&a[3])?
                                    != BODY
                                        + plan.width.trap_offset.ok_or("sum trap absent")? as u64
                            {
                                return err("sum actual active tag guard differs");
                            }
                            load_store(&a[4], false, g.payload_slot)?;
                            trap_branches.push((a[3].ip() - BODY) as usize);
                        }
                        let (last, body) = ins.split_last().ok_or("Copy scalar fill empty")?;
                        load_store(last, true, stagebase + fill.to)?;
                        let mut observed_reads = vec![];
                        for i in body {
                            if let Some((write, slot)) = lane(i)? {
                                if slot < stagebase && !write {
                                    observed_reads.push(slot);
                                } else if !(scratch..used).contains(&slot) {
                                    return err("Copy scalar fill touches owner/stage/padding");
                                }
                            }
                        }
                        if &observed_reads != reads {
                            return err("Copy scalar original local reads differ");
                        }
                    }
                }
                cursor = fill.end;
            }
            if let Some(d) = dispatch.filter(|d| d.read) {
                if !stage.fills.is_empty() || cursor != d.guard_start || stage.end != d.end {
                    return err("dynamic read stage fill envelope");
                }
                cursor = d.end;
                covered.fill(true);
            }
            if cursor != stage.end || covered.iter().any(|b| !*b) {
                return err("Copy incomplete stage fill");
            }
            if let Some(d) = dispatch.filter(|d| !d.read) {
                if stage.dest.is_some() || stage.end != d.guard_start || stage.commit_end != d.end {
                    return err("dynamic write commit envelope");
                }
                cursor = stage.commit_end;
                continue;
            }
            let ins = region(&code, stage.end, stage.commit_end)?;
            if let Some(dst) = stage.dest {
                if dst
                    .checked_add(stage.words)
                    .is_none_or(|n| n > plan.local_words)
                    || ins.len() != stage.words * 2
                {
                    return err("Copy commit extent");
                }
                for (n, pair) in ins.as_chunks::<2>().0.iter().enumerate() {
                    load_store(&pair[0], false, stagebase + n)?;
                    load_store(&pair[1], true, dst + n)?;
                }
            } else {
                if stage.words != 1 || ins.len() != 1 {
                    return err("Copy scalar stage result commit");
                }
                load_store(&ins[0], false, stagebase)?;
            }
            cursor = stage.commit_end;
        }
        let tail = bytes
            .get(193 + cursor..193 + limit)
            .ok_or("Copy block tail extent")?;
        match block.tail {
            CopyMachineTail::Jump(to) => {
                let j = code.get(&cursor).ok_or("Copy jump absent")?;
                if tail.len() != 5 || tail[0] != 0xe9 || Cpu::target(j)? != target(to)? {
                    return err("Copy exact jump differs");
                }
            }
            CopyMachineTail::Branch(yes, no) => {
                let j = code.get(&(cursor + 3)).ok_or("Copy branch absent")?;
                let e = code.get(&(cursor + 9)).ok_or("Copy false jump absent")?;
                if tail.len() != 14
                    || tail[..5] != [0x48, 0x85, 0xc0, 0x0f, 0x85]
                    || tail[9] != 0xe9
                    || Cpu::target(j)? != target(yes)?
                    || Cpu::target(e)? != target(no)?
                {
                    return err("Copy exact branch differs");
                }
            }
            CopyMachineTail::Return if tail == [0x48, 0x89, 0xec, 0x5d, 0xc3] => {}
            CopyMachineTail::Dead if tail == [0x0f, 0x0b] && block.stages.is_empty() => {}
            _ => return err("Copy exact source tail differs"),
        }
    }
    if used_dispatch.len() != dynamic.len() {
        return err("Copy extra dynamic dispatch metadata");
    }
    if used_sum.len() != sum.len() {
        return err("Copy extra nominal sum guard metadata");
    }
    check_width_with_dispatch_traps(bytes, &plan.width, &trap_branches)?;
    Ok(code)
}
fn snapshot(cpu: &Cpu<'_>, n: usize) -> Result<Vec<Option<u64>>, String> {
    let rbp = cpu.reg(R::RBP)?;
    (0..n)
        .map(|slot| {
            let addr = rbp - 8 * (slot as u64 + 1);
            let count = (0..8)
                .filter(|i| cpu.stack.contains_key(&(addr + i)))
                .count();
            if count == 0 {
                Ok(None)
            } else if count == 8 {
                cpu.mem(addr, 8).map(Some)
            } else {
                err("Copy partial lane initialization")
            }
        })
        .collect()
}
#[doc(hidden)]
pub fn model_closed_o0_copy_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &CopyMachinePlan,
) -> Result<CopyMachineObservation, String> {
    model_copy(bytes, fuel, plan, &[], &[])
}
#[doc(hidden)]
pub fn model_closed_o0_dynamic_copy_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &CopyMachinePlan,
    dynamic: &[CopyDynamicStage],
) -> Result<CopyMachineObservation, String> {
    if dynamic.is_empty() {
        return err("dynamic Copy requires at least one source dispatch");
    }
    model_copy(bytes, fuel, plan, dynamic, &[])
}
#[doc(hidden)]
pub fn model_closed_o0_sum_copy_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &CopyMachinePlan,
    sum: &[CopySumGuard],
) -> Result<CopyMachineObservation, String> {
    model_copy(bytes, fuel, plan, &[], sum)
}
fn model_copy(
    bytes: &[u8],
    fuel: u64,
    plan: &CopyMachinePlan,
    dynamic: &[CopyDynamicStage],
    sum: &[CopySumGuard],
) -> Result<CopyMachineObservation, String> {
    if fuel > 100_000 {
        return err("Copy bounded fuel");
    }
    let image = Image::new(bytes, None)?;
    let code = catalog(bytes, &image, plan, dynamic, sum)?;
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
    for reg in [R::RBP, R::RBX, R::R12, R::R13, R::R14, R::R15] {
        cpu.setreg(reg, 0)?;
    }
    let mut steps = 0;
    let step = |cpu: &mut Cpu<'_>, steps: &mut u64| -> Result<Option<u64>, String> {
        if *steps >= fuel {
            return err("Copy bounded fuel exhausted (inconclusive)");
        }
        *steps += 1;
        let i = cpu.image.instr(cpu.ip)?;
        cpu.step(&i)
    };
    let run_to = |cpu: &mut Cpu<'_>, steps: &mut u64, end: u64, lo: u64| -> Result<(), String> {
        while cpu.ip != end {
            if cpu.ip < lo || cpu.ip >= end || step(cpu, steps)?.is_some() {
                return err("Copy execution escaped exact region");
            }
        }
        Ok(())
    };
    if cpu.ip != BASE
        || step(&mut cpu, &mut steps)?.is_some()
        || cpu.ip != BODY
        || cpu.reg(R::RSP)? != STACK_TOP - 8
        || cpu.mem(STACK_TOP - 8, 8)? != BASE + 5
    {
        return err("Copy startup call ABI");
    }
    let jump = BODY + if plan.width.frame_bytes == 0 { 4 } else { 11 };
    run_to(&mut cpu, &mut steps, jump, BODY)?;
    if step(&mut cpu, &mut steps)?.is_some() {
        return err("Copy prologue exit");
    }
    let mut block = plan.entry;
    let mut visited = BTreeSet::new();
    let mut events = vec![];
    loop {
        if !visited.insert(block)
            || cpu.ip != BODY + plan.width.block_offsets[block] as u64
            || cpu.reg(R::RBP)? != STACK_TOP - 16
        {
            return err("Copy repeated/incorrect block");
        }
        events.push(CopyMachineEvent::Enter(block));
        for stage in &plan.blocks[block].stages {
            if cpu.ip != BODY + stage.start as u64 {
                return err("Copy actual skipped stage");
            }
            let before = snapshot(&cpu, plan.local_words)?;
            let dispatch = dynamic.iter().find(|d| d.id == stage.id);
            let mut selected = None;
            for fill in &stage.fills {
                if cpu.ip != BODY + fill.start as u64 {
                    return err("Copy actual skipped fill");
                }
                let mut writes = BTreeSet::new();
                let mut scratch_fresh = BTreeSet::new();
                let mut reads = vec![];
                let end = BODY + fill.end as u64;
                while cpu.ip != end {
                    if !(BODY + fill.start as u64..end).contains(&cpu.ip) {
                        return err("Copy fill escaped");
                    }
                    let i = cpu.image.instr(cpu.ip)?;
                    if let Some((write, slot)) = lane(&i)? {
                        if slot < plan.local_words {
                            if write || before[slot].is_none() {
                                return err("Copy uninitialized/modified original");
                            }
                            reads.push(slot);
                        } else if slot >= plan.local_words + plan.stage_words {
                            if write {
                                scratch_fresh.insert(slot);
                            } else if !scratch_fresh.contains(&slot) {
                                return err("Copy stale scratch read");
                            }
                        } else if !write || !writes.insert(slot) {
                            return err("Copy extra/stale staged lane access");
                        }
                    }
                    if step(&mut cpu, &mut steps)?.is_some() {
                        return err("Copy fill early exit");
                    }
                }
                let want = (plan.local_words + fill.to..plan.local_words + fill.to + fill.words)
                    .collect::<BTreeSet<_>>();
                let want_reads = match &fill.kind {
                    CopyMachineFillKind::Copy { from } => (*from..*from + fill.words).collect(),
                    CopyMachineFillKind::Immediate(_) => vec![],
                    CopyMachineFillKind::Scalar { reads } => reads.clone(),
                };
                if writes != want || reads != want_reads {
                    return err("Copy actual fill read/write trace differs");
                }
            }
            if let Some(d) = dispatch.filter(|d| d.read) {
                let index = run_dispatch(&mut cpu, &mut steps, stage, d, &before, &step)?;
                selected = Some(index);
            }
            if snapshot(&cpu, plan.local_words)? != before {
                return err("Copy owner mutated before completed snapshot");
            }
            let rbp = cpu.reg(R::RBP)?;
            let rhs = (0..stage.words)
                .map(|n| cpu.mem(rbp - 8 * (plan.local_words + n + 1) as u64, 8))
                .collect::<Result<Vec<_>, _>>()?;
            if let Some(d) = dispatch.filter(|d| !d.read) {
                let index = run_dispatch(&mut cpu, &mut steps, stage, d, &before, &step)?;
                selected = Some(index);
            } else {
                run_to(
                    &mut cpu,
                    &mut steps,
                    BODY + stage.commit_end as u64,
                    BODY + stage.end as u64,
                )?;
            }
            let after = snapshot(&cpu, plan.local_words)?;
            let dest = stage.dest.or_else(|| {
                dispatch
                    .filter(|d| !d.read)
                    .and_then(|d| selected.map(|i| d.arms[i].first_word))
            });
            if let Some(dst) = dest {
                let mut expected = before.clone();
                for (n, &v) in rhs.iter().enumerate() {
                    expected[dst + n] = Some(v);
                }
                if after != expected {
                    return err("Copy actual commit/peer state differs");
                }
            } else if after != before || rhs.as_slice() != [cpu.reg(R::RAX)?] {
                return err("Copy actual scalar result stage differs");
            }
            if let Some(index) = selected {
                events.push(CopyMachineEvent::Selected {
                    id: stage.id,
                    index,
                });
            }
            events.push(CopyMachineEvent::Stage {
                id: stage.id,
                before,
                rhs,
                after,
            });
        }
        match plan.blocks[block].tail {
            CopyMachineTail::Jump(to) => {
                if step(&mut cpu, &mut steps)?.is_some() {
                    return err("Copy unexpected jump exit");
                }
                block = to;
            }
            CopyMachineTail::Branch(yes, no) => {
                let cond = cpu.reg(R::RAX)?;
                for _ in 0..if cond == 0 {
                    3
                } else if cond == 1 {
                    2
                } else {
                    return err("Copy noncanonical branch");
                } {
                    if step(&mut cpu, &mut steps)?.is_some() {
                        return err("Copy branch exit");
                    }
                }
                block = if cond == 0 { no } else { yes };
            }
            CopyMachineTail::Return => {
                let word = cpu.reg(R::RAX)?;
                for _ in 0..3 {
                    if step(&mut cpu, &mut steps)?.is_some() {
                        return err("Copy body exit");
                    }
                }
                if cpu.ip != BASE + 5 || cpu.reg(R::RSP)? != STACK_TOP || cpu.reg(R::RBP)? != 0 {
                    return err("Copy original return ABI");
                }
                for _ in 0..2 {
                    if step(&mut cpu, &mut steps)?.is_some() {
                        return err("Copy early startup exit");
                    }
                }
                if cpu.ip != BASE + 13 || step(&mut cpu, &mut steps)? != Some(word) {
                    return err("Copy final full exit differs");
                }
                return Ok(CopyMachineObservation {
                    elf: ElfObservation {
                        exit: word as u8,
                        exit_arg: word,
                        instructions: steps,
                    },
                    events,
                });
            }
            CopyMachineTail::Dead => return err("Copy executed proof-dead block"),
        }
        if !code.contains_key(
            &usize::try_from(cpu.ip.checked_sub(BODY).ok_or("Copy PC before body")?)
                .map_err(|_| "Copy PC overflow")?,
        ) {
            return err("Copy PC not decoded boundary");
        }
    }
}
