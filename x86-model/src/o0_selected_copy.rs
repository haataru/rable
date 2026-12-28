//! Opt-in concrete observer of the selected Copy callback model. Does not
//! execute files/processes. Frames and exact hidden-result stores are bounded.
use super::{Cpu, ElfObservation, Flags, Image, K, M, R, Reg, STACK_LOW, STACK_TOP, err};
use std::collections::BTreeMap;
const ARGS: [R; 6] = [R::RDI, R::RSI, R::RDX, R::RCX, R::R8, R::R9];

#[derive(Clone, Debug)]
pub struct CopyCallModelFrame {
    pub id: usize,
    pub start: usize,
    pub end: usize,
    pub frame_bytes: usize,
    pub hidden_words: Option<usize>,
    pub local_words: usize,
    pub local_writes: BTreeMap<usize, i32>,
    pub hidden_stores: BTreeMap<usize, usize>,
}
#[derive(Clone, Debug)]
pub struct CopyCallModelSite {
    pub caller: usize,
    pub offset: usize,
    pub callee: usize,
    pub argument_words: usize,
    pub hidden_slots: Vec<i32>,
    pub hidden_base: Option<i32>,
}
#[derive(Clone, Debug)]
pub struct CopyCallModelPlan {
    pub wrapper_start: usize,
    pub frames: Vec<CopyCallModelFrame>,
    pub sites: Vec<CopyCallModelSite>,
}
#[derive(Clone, Debug)]
pub struct CopyCheckpoint {
    pub function: usize,
    pub offset: usize,
    pub activation: usize,
    pub slots: Vec<(i32, u64)>,
    pub rax: Option<u64>,
    pub args: Vec<(usize, u64)>,
}
#[derive(Debug, Eq, PartialEq)]
pub struct CopyCallModelObservation {
    pub elf: ElfObservation,
    pub checkpoints: usize,
    pub calls: usize,
    pub hidden_writes: usize,
}
struct Activation {
    id: usize,
    f: usize,
    entry_sp: u64,
    return_pc: u64,
    caller_sp: u64,
    caller_snapshot: Vec<Option<u8>>,
    hidden: Option<u64>,
    hidden_written: usize,
    rbp: u64,
}
fn snapshot(c: &Cpu<'_>, lo: u64) -> Result<Vec<Option<u8>>, String> {
    if lo < STACK_LOW || lo > STACK_TOP || STACK_TOP - lo > 32768 {
        return err("selected Copy caller snapshot extent");
    }
    Ok((lo..STACK_TOP).map(|p| c.stack.get(&p).copied()).collect())
}
fn address(rbp: u64, offset: i32) -> Result<u64, String> {
    rbp.checked_add_signed(i64::from(offset))
        .ok_or_else(|| "selected Copy displacement".into())
}
fn local(rbp: u64, frame: usize, disp: i32) -> Result<u64, String> {
    if disp >= 0 || disp.unsigned_abs() as usize > frame || !disp.unsigned_abs().is_multiple_of(8) {
        return err("selected Copy frame local");
    }
    address(rbp, disp)
}
#[doc(hidden)]
pub fn model_selected_copy_calls_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &CopyCallModelPlan,
    checks: &[CopyCheckpoint],
) -> Result<CopyCallModelObservation, String> {
    if fuel > 100_000 || checks.len() > 16384 || plan.frames.len() > 65 || plan.sites.len() > 4096 {
        return err("selected Copy model bound");
    }
    let image = Image::new(bytes, None)?;
    let base = image
        .entry
        .checked_add(plan.wrapper_start as u64)
        .ok_or("selected Copy base")?;
    let mut frames = BTreeMap::new();
    let mut starts = BTreeMap::new();
    let mut next = 0;
    for f in &plan.frames {
        if f.start != next
            || f.end <= f.start
            || f.frame_bytes > 2048
            || !f.frame_bytes.is_multiple_of(16)
            || f.hidden_words.is_some_and(|n| n > 32)
            || f.local_words > f.frame_bytes / 8
            || f.local_writes.iter().any(|(at, d)| {
                *at >= f.end - f.start
                    || *d >= 0
                    || d.unsigned_abs() as usize > f.local_words * 8
                    || !d.unsigned_abs().is_multiple_of(8)
            })
            || frames.insert(f.id, f).is_some()
            || starts.insert(base + f.start as u64, f.id).is_some()
            || f.hidden_stores.iter().any(|(at, lane)| {
                *at >= f.end - f.start || f.hidden_words.is_none_or(|n| *lane >= n)
            })
        {
            return err("selected Copy frame partition");
        }
        next = f.end;
    }
    let mut sites = BTreeMap::new();
    for s in &plan.sites {
        let f = *frames.get(&s.caller).ok_or("selected Copy caller absent")?;
        let g = *frames.get(&s.callee).ok_or("selected Copy callee absent")?;
        if s.offset + 5 > f.end - f.start
            || s.argument_words > 6
            || s.hidden_slots.len() != g.hidden_words.unwrap_or(0)
            || s.hidden_base.is_some() != g.hidden_words.is_some()
            || sites.insert((s.caller, s.offset), s).is_some()
        {
            return err("selected Copy call catalog");
        }
        if let Some(b) = s.hidden_base {
            local(32768, f.frame_bytes, b)?;
            for (i, &slot) in s.hidden_slots.iter().enumerate() {
                if slot != b + i as i32 * 8 {
                    return err("selected Copy hidden ascending slots");
                }
                local(32768, f.frame_bytes, slot)?;
            }
        }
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
    let mut active: Vec<Activation> = vec![];
    let mut cursor = 0;
    let mut seq = 0;
    let mut calls = 0;
    let mut hidden_writes = 0;
    let mut completed = false;
    for step in 0..fuel {
        let ip = cpu.ip;
        let ins = cpu.image.instr(ip)?;
        let depth = active.len();
        if let Some(a) = active.last_mut() {
            let f = frames[&a.f];
            let off = usize::try_from(
                ip.checked_sub(base + f.start as u64)
                    .ok_or("selected Copy PC outside frame")?,
            )
            .map_err(|_| "selected Copy PC")?;
            if off >= f.end - f.start {
                return err("selected Copy PC outside frame");
            }
            while let Some(c) = checks.get(cursor) {
                if c.function != a.f || c.activation != a.id || c.offset != off {
                    break;
                }
                if !c.slots.is_empty() && cpu.reg(R::RBP)? != a.rbp {
                    return err("selected Copy checkpoint frame");
                }
                for &(disp, w) in &c.slots {
                    if cpu.mem(local(a.rbp, f.frame_bytes, disp)?, 8)? != w {
                        return err("selected Copy checkpoint local word differs");
                    }
                }
                if let Some(w) = c.rax {
                    if cpu.reg(R::RAX)? != w {
                        return err("selected Copy checkpoint RAX differs");
                    }
                }
                if c.args.len() > 6
                    || c.args
                        .iter()
                        .any(|&(i, w)| i >= 6 || cpu.reg(ARGS[i]) != Ok(w))
                {
                    return err("selected Copy checkpoint argument word differs");
                }
                cursor += 1;
            }
            if ins.mnemonic() == M::Call {
                let s = *sites
                    .get(&(a.f, off))
                    .ok_or("selected Copy unexpected machine call")?;
                let g = frames[&s.callee];
                let sp = cpu.reg(R::RSP)?;
                if sp != a.rbp - f.frame_bytes as u64
                    || sp % 16 != 0
                    || cpu.reg(R::RBP)? != a.rbp
                    || ins.len() != 5
                    || Cpu::target(&ins)? != base + g.start as u64
                    || depth >= 8
                {
                    return err("selected Copy CALL geometry");
                }
                let hidden = s
                    .hidden_base
                    .map(|d| local(a.rbp, f.frame_bytes, d))
                    .transpose()?;
                if let Some(h) = hidden {
                    if cpu.reg(R::RDI)? != h {
                        return err("selected Copy actual hidden pointer differs");
                    }
                }
                let saved = snapshot(&cpu, sp)?;
                let return_pc = ins.next_ip();
                if cpu.step(&ins)?.is_some()
                    || cpu.ip != base + g.start as u64
                    || cpu.reg(R::RSP)? != sp - 8
                    || cpu.mem(sp - 8, 8)? != return_pc
                {
                    return err("selected Copy actual CALL transfer");
                }
                active.push(Activation {
                    id: seq,
                    f: g.id,
                    entry_sp: sp - 8,
                    return_pc,
                    caller_sp: sp,
                    caller_snapshot: saved,
                    hidden,
                    hidden_written: 0,
                    rbp: sp - 16,
                });
                seq += 1;
                calls += 1;
                continue;
            }
            if ins.mnemonic() == M::Ret {
                if cpu.reg(R::RSP)? != a.entry_sp
                    || cpu.mem(a.entry_sp, 8)? != a.return_pc
                    || a.hidden_written != f.hidden_words.unwrap_or(0)
                {
                    return err("selected Copy return/sret count");
                }
                if f.hidden_words.is_some() && cpu.reg(R::RAX)? != 0 {
                    return err("selected Copy sret sentinel");
                }
                let mut expected = a.caller_snapshot.clone();
                if let Some(h) = a.hidden {
                    for j in 0..a.hidden_written * 8 {
                        let p = h + j as u64;
                        let k = usize::try_from(p - a.caller_sp)
                            .map_err(|_| "selected Copy result addr")?;
                        *expected.get_mut(k).ok_or("selected Copy result extent")? =
                            cpu.stack.get(&p).copied();
                    }
                }
                let saved_rbp = cpu.mem(a.entry_sp - 8, 8)?;
                if cpu.reg(R::RBP)? != saved_rbp
                    || cpu.step(&ins)?.is_some()
                    || cpu.ip != a.return_pc
                    || cpu.reg(R::RSP)? != a.caller_sp
                    || snapshot(&cpu, a.caller_sp)? != expected
                {
                    return err("selected Copy caller frame changed");
                }
                active.pop();
                if active.is_empty() {
                    completed = true;
                }
                continue;
            }
            if let Some(&disp) = f.local_writes.get(&off) {
                if ins.mnemonic() != M::Mov
                    || ins.op0_kind() != K::Memory
                    || ins.op1_kind() != K::Register
                    || cpu.addr(&ins)? != local(a.rbp, f.frame_bytes, disp)?
                    || Cpu::width(&ins, 0)? != 8
                {
                    return err("selected Copy source local store exact instruction differs");
                }
            }
            if ins.op0_kind() == K::Memory || ins.op1_kind() == K::Memory {
                let addr = cpu.addr(&ins)?;
                if ins.op0_kind() == K::Memory
                    && addr < a.rbp
                    && addr >= a.rbp - (f.local_words * 8) as u64
                    && !f.local_writes.contains_key(&off)
                {
                    return err(
                        "selected Copy source local write outside assignment/ingress/result",
                    );
                }
                if let Some(&lane) = f.hidden_stores.get(&off) {
                    let h = a.hidden.ok_or("selected Copy missing hidden destination")?;
                    if lane != a.hidden_written
                        || addr != h + 8 * lane as u64
                        || ins.mnemonic() != M::Mov
                        || ins.op0_kind() != K::Memory
                        || ins.op1_register() != R::RAX
                        || ins.memory_base() != R::RDX
                        || ins.memory_index() != R::None
                        || Cpu::width(&ins, 0)? != 8
                    {
                        return err("selected Copy actual hidden store lane differs");
                    }
                    let word = cpu.reg(R::RAX)?;
                    if cpu.step(&ins)?.is_some() || cpu.mem(addr, 8)? != word {
                        return err("selected Copy hidden store bytes");
                    }
                    a.hidden_written += 1;
                    hidden_writes += 1;
                    continue;
                }
                // LEA is only a checked local address, not a dereference.
                if ins.memory_base() != R::RBP
                    || ins.memory_index() != R::None
                    || cpu.reg(R::RBP)? != a.rbp
                    || addr < a.rbp - f.frame_bytes as u64
                    || addr + 8 > a.rbp
                    || addr % 8 != 0
                    || (ins.mnemonic() != M::Lea
                        && Cpu::width(&ins, if ins.op0_kind() == K::Memory { 0 } else { 1 })? != 8)
                {
                    return err("selected Copy unauthorized memory access");
                }
            }
            // Only exact selected Copy integer/branch/frame forms; no foreign
            // calls, syscalls, indirect control flow, arbitrary stack effects.
            if !matches!(
                ins.mnemonic(),
                M::Mov
                    | M::Lea
                    | M::Push
                    | M::Pop
                    | M::Add
                    | M::Sub
                    | M::Imul
                    | M::And
                    | M::Or
                    | M::Xor
                    | M::Not
                    | M::Neg
                    | M::Cmp
                    | M::Test
                    | M::Jmp
                    | M::Je
                    | M::Jne
                    | M::Ja
                    | M::Jae
                    | M::Jb
                    | M::Jbe
                    | M::Jl
                    | M::Jle
                    | M::Jg
                    | M::Jge
                    | M::Sete
                    | M::Setne
                    | M::Seta
                    | M::Setae
                    | M::Setb
                    | M::Setbe
                    | M::Setl
                    | M::Setle
                    | M::Setg
                    | M::Setge
                    | M::Movzx
                    | M::Movsx
                    | M::Movsxd
                    | M::Shl
                    | M::Shr
                    | M::Sar
                    | M::Cqo
                    | M::Div
                    | M::Idiv
                    | M::Ud2
            ) {
                return err("selected Copy opcode outside subset");
            }
            if ins.mnemonic() == M::Push && (off != 0 || ins.op0_register() != R::RBP)
                || ins.mnemonic() == M::Pop && ins.op0_register() != R::RBP
            {
                return err("selected Copy stack instruction");
            }
            if cpu.step(&ins)?.is_some() {
                return err("selected Copy premature exit");
            }
        } else if ip < base {
            if ins.mnemonic() == M::Call {
                if completed
                    || !active.is_empty()
                    || Cpu::target(&ins)? != base
                    || cpu.reg(R::RSP)? != STACK_TOP
                {
                    return err("selected Copy startup call");
                }
                let f = frames[&starts[&base]];
                let return_pc = ins.next_ip();
                if cpu.step(&ins)?.is_some() {
                    return err("selected Copy startup transfer");
                }
                active.push(Activation {
                    id: seq,
                    f: f.id,
                    entry_sp: STACK_TOP - 8,
                    return_pc,
                    caller_sp: STACK_TOP,
                    caller_snapshot: vec![],
                    hidden: None,
                    hidden_written: 0,
                    rbp: STACK_TOP - 16,
                });
                seq += 1;
            } else if let Some(exit) = cpu.step(&ins)? {
                if !completed || cursor != checks.len() || cpu.reg(R::RSP)? != STACK_TOP {
                    return err("selected Copy incomplete chronology");
                }
                return Ok(CopyCallModelObservation {
                    elf: ElfObservation {
                        exit: exit as u8,
                        exit_arg: exit,
                        instructions: step + 1,
                    },
                    checkpoints: cursor,
                    calls,
                    hidden_writes,
                });
            }
        } else {
            return err("selected Copy control escaped activation");
        }
        if cpu.reg(R::RSP)? < STACK_TOP - 32768 || cpu.reg(R::RSP)? > STACK_TOP {
            return err("selected Copy stack bound");
        }
    }
    err("selected Copy model fuel exhausted")
}
