//! Exact static selected companion bodies in a retained linked image.
//! Existing mixed CPU observer remains unchanged; no execution or admission.
use super::o0_calls::{
    O0WordKind, WideCallFunction, WideCallTail, load, store, wide_word_instruction, word_reg,
};
use super::{Cpu, Instruction, K, M, R, err};
use iced_x86::{Decoder, DecoderOptions};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedCompanionCall {
    pub block: usize,
    pub offset: usize,
    pub target: u64,
    pub destination: usize,
    pub arity: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedCompanionBody {
    pub address: u64,
    pub locals: usize,
    pub scratch: usize,
    pub staging: usize,
    pub params: Vec<usize>,
    pub source: WideCallFunction,
    pub calls: Vec<SelectedCompanionCall>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedCompanionWrapper {
    pub address: u64,
    pub target: u64,
    pub params: Vec<O0WordKind>,
    pub call_offset: usize,
    pub invalid_offset: usize,
}
const ARG: [R; 6] = [R::RDI, R::RSI, R::RDX, R::RCX, R::R8, R::R9];
fn decoded(bytes: &[u8], base: u64) -> Result<BTreeMap<usize, Instruction>, String> {
    if bytes.is_empty()
        || bytes.len() > 1024 * 1024
        || base.checked_add(bytes.len() as u64).is_none()
    {
        return err("selected companion code extent");
    }
    let mut dec = Decoder::with_ip(64, bytes, base, DecoderOptions::NONE);
    let mut map = BTreeMap::new();
    while dec.can_decode() {
        let i = dec.decode();
        if i.is_invalid()
            || i.has_lock_prefix()
            || i.has_rep_prefix()
            || i.has_repne_prefix()
            || i.segment_prefix() != R::None
        {
            return err("selected companion invalid/prefixed instruction");
        }
        let at = usize::try_from(i.ip() - base).map_err(|_| "selected companion PC extent")?;
        if map.insert(at, i).is_some() {
            return err("selected companion duplicate instruction");
        }
    }
    Ok(map)
}
fn at(code: &BTreeMap<usize, Instruction>, offset: usize) -> Result<&Instruction, String> {
    code.get(&offset)
        .ok_or("selected companion absent decoded instruction".into())
}
fn exact_prefix(bytes: &[u8], frame: usize) -> Result<usize, String> {
    if frame > 2048 || !frame.is_multiple_of(16) {
        return err("selected companion frame bound");
    }
    let mut p = vec![0x55, 0x48, 0x89, 0xe5];
    if frame != 0 {
        p.extend([0x48, 0x81, 0xec]);
        p.extend((frame as u32).to_le_bytes());
    }
    if !bytes.starts_with(&p) {
        return err("selected companion frame prologue differs");
    }
    Ok(p.len())
}
fn rel(i: &Instruction, kind: M, target: u64, len: usize) -> Result<(), String> {
    if i.mnemonic() != kind || i.len() != len || Cpu::target(i)? != target {
        return err("selected companion exact branch target differs");
    }
    Ok(())
}
fn regs(i: &Instruction, m: M, a: R, b: R) -> bool {
    i.mnemonic() == m
        && i.op0_kind() == K::Register
        && i.op1_kind() == K::Register
        && i.op0_register() == a
        && i.op1_register() == b
}
fn imm(i: &Instruction, r: R, v: u64) -> bool {
    i.mnemonic() == M::Mov
        && i.op0_register() == r
        && i.op1_kind() == K::Immediate64
        && i.immediate64() == v
        && i.len() == 10
}
fn branch(i: &Instruction) -> bool {
    matches!(
        i.mnemonic(),
        M::Jmp | M::Jb | M::Jae | M::Je | M::Jne | M::Jbe | M::Ja | M::Jl | M::Jge | M::Jle | M::Jg
    )
}
#[doc(hidden)]
pub fn check_selected_companion_wrapper(
    bytes: &[u8],
    w: &SelectedCompanionWrapper,
) -> Result<(), String> {
    check_wrapper(bytes, w, 2)
}
/// Independent exact six-word original report wrapper. Keeps the mixed
/// two-word gate unchanged.
#[doc(hidden)]
pub fn check_selected_copy_wrapper(
    bytes: &[u8],
    target: u64,
    params: Vec<O0WordKind>,
    call_offset: usize,
    invalid_offset: usize,
) -> Result<(), String> {
    if params
        != [
            O0WordKind::U64,
            O0WordKind::U64,
            O0WordKind::U64,
            O0WordKind::U8,
            O0WordKind::U8,
            O0WordKind::Bool,
        ]
    {
        return err("selected report wrapper original formals");
    }
    check_wrapper(
        bytes,
        &SelectedCompanionWrapper {
            address: 0,
            target,
            params,
            call_offset,
            invalid_offset,
        },
        6,
    )
}
fn check_wrapper(bytes: &[u8], w: &SelectedCompanionWrapper, max: usize) -> Result<(), String> {
    if w.params.len() > max {
        return err("selected wrapper arity");
    }
    let frame = w.params.len().div_ceil(2) * 16;
    let code = decoded(bytes, w.address)?;
    let mut pc = exact_prefix(bytes, frame)?;
    for (n, &reg) in ARG.iter().take(w.params.len()).enumerate() {
        let i = at(&code, pc)?;
        if store(i, w.params.len())? != (n, reg) || i.len() != 7 {
            return err("selected wrapper exact formal home");
        }
        pc += i.len();
    }
    for (n, &kind) in w.params.iter().enumerate() {
        let max = match kind {
            O0WordKind::U64 => continue,
            O0WordKind::U8 => 255,
            O0WordKind::Bool => 1,
            _ => return err("selected wrapper unsupported boundary type"),
        };
        let i = at(&code, pc)?;
        if load(i, w.params.len())? != (n, R::RAX) || i.len() != 7 {
            return err("selected wrapper original ingress home");
        }
        pc += i.len();
        let i = at(&code, pc)?;
        if !imm(i, R::RCX, max) {
            return err("selected wrapper original full upper word");
        }
        pc += i.len();
        let i = at(&code, pc)?;
        if !regs(i, M::Cmp, R::RAX, R::RCX) {
            return err("selected wrapper original ingress compare");
        }
        pc += i.len();
        let i = at(&code, pc)?;
        rel(i, M::Ja, w.address + w.invalid_offset as u64, 6)?;
        pc += i.len();
    }
    for (n, &reg) in ARG.iter().take(w.params.len()).enumerate() {
        let i = at(&code, pc)?;
        if load(i, w.params.len())? != (n, reg) || i.len() != 7 {
            return err("selected wrapper argument reload");
        }
        pc += i.len();
    }
    if pc != w.call_offset {
        return err("selected wrapper call offset differs");
    }
    let i = at(&code, pc)?;
    rel(i, M::Call, w.target, 5)?;
    pc += i.len();
    let i = at(&code, pc)?;
    if !regs(i, M::Mov, R::RDX, R::RAX) {
        return err("selected wrapper actual RDX result transfer differs");
    }
    pc += i.len();
    let i = at(&code, pc)?;
    if !imm(i, R::RAX, 0) {
        return err("selected wrapper successful full RAX status differs");
    }
    pc += i.len();
    if bytes.get(pc..pc + 5) != Some(&[0x48, 0x89, 0xec, 0x5d, 0xc3]) || pc + 5 != w.invalid_offset
    {
        return err("selected wrapper successful return differs");
    }
    pc += 5;
    let i = at(&code, pc)?;
    if !imm(i, R::RAX, 0) {
        return err("selected wrapper invalid zero value");
    }
    pc += i.len();
    let i = at(&code, pc)?;
    if !regs(i, M::Mov, R::RDX, R::RAX) {
        return err("selected wrapper invalid RDX value");
    }
    pc += i.len();
    let i = at(&code, pc)?;
    if !imm(i, R::RAX, 1) {
        return err("selected wrapper invalid full status");
    }
    pc += i.len();
    if bytes.get(pc..) != Some(&[0x48, 0x89, 0xec, 0x5d, 0xc3]) {
        return err("selected wrapper invalid epilogue/extent");
    }
    Ok(())
}
#[doc(hidden)]
pub fn check_selected_companion_body(
    bytes: &[u8],
    p: &SelectedCompanionBody,
) -> Result<(), String> {
    let s = &p.source;
    let base = p.address;
    let offsets = &s.width.block_offsets;
    let used = p
        .locals
        .checked_add(p.scratch)
        .and_then(|n| n.checked_add(p.staging))
        .ok_or("selected body words overflow")?;
    let code = decoded(bytes, base)?;
    if used > 256
        || used.div_ceil(2) * 16 != s.width.frame_bytes
        || p.params.len() > 6
        || p.staging > 6
        || offsets.len() != s.tails.len()
        || offsets.is_empty()
        || s.entry >= offsets.len()
        || offsets.windows(2).any(|p| p[0] >= p[1])
    {
        return err("selected body original geometry");
    }
    let end = s.width.trap_offset.unwrap_or(bytes.len());
    if end > bytes.len() || offsets.iter().any(|&a| a >= end || !code.contains_key(&a)) {
        return err("selected body block boundary");
    }
    let mut pc = exact_prefix(bytes, s.width.frame_bytes)?;
    let mut formals = BTreeSet::new();
    for (&id, &reg) in p.params.iter().zip(&ARG) {
        let i = at(&code, pc)?;
        if id >= p.locals || !formals.insert(id) || store(i, used)? != (id, reg) || i.len() != 7 {
            return err("selected body exact formal home");
        }
        pc += i.len();
    }
    let i = at(&code, pc)?;
    rel(i, M::Jmp, base + offsets[s.entry] as u64, 5)?;
    if pc + 5 != offsets[0] {
        return err("selected body entry/first block differs");
    }
    let mut branches = BTreeSet::from([pc]);
    pc += 5;
    let trap = s.width.trap_offset.map(|t| base + t as u64);
    if let Some(t) = s.width.trap_offset
        && (bytes.get(t..) != Some(&[0x0f, 0x0b]) || !code.contains_key(&t))
    {
        return err("selected body exact common guard trap");
    }
    let mut prev = pc;
    for g in &s.width.guards {
        if g.start < prev
            || g.start > g.end
            || g.end > end
            || !code.contains_key(&g.start)
            || !code.contains_key(&g.end)
            || !offsets.iter().enumerate().any(|(i, &lo)| {
                lo <= g.start && g.end <= offsets.get(i + 1).copied().unwrap_or(end)
            })
        {
            return err("selected body guard region differs");
        }
        prev = g.end;
        let region = code
            .range(g.start..g.end)
            .map(|(_, i)| *i)
            .collect::<Vec<_>>();
        if region
            .last()
            .is_some_and(|i| i.next_ip() != base + g.end as u64)
        {
            return err("selected body guard crosses instruction");
        }
        super::o0_width::guard(&region, g.kind, trap)?;
        branches.extend(
            region
                .iter()
                .filter(|i| branch(i))
                .map(|i| (i.ip() - base) as usize),
        );
    }
    let target = |b: usize| {
        offsets
            .get(b)
            .map(|&at| base + at as u64)
            .ok_or("selected body original edge absent")
    };
    let mut epilogue = BTreeSet::new();
    for (n, t) in s.tails.iter().enumerate() {
        let lo = offsets[n];
        let hi = offsets.get(n + 1).copied().unwrap_or(end);
        let tail = |len: usize| {
            hi.checked_sub(len)
                .filter(|&v| v >= lo)
                .ok_or("selected body tail extent")
        };
        match *t {
            WideCallTail::Jump(to) => {
                let a = tail(5)?;
                rel(at(&code, a)?, M::Jmp, target(to)?, 5)?;
                branches.insert(a);
            }
            WideCallTail::Branch(yes, no) => {
                let a = tail(14)?;
                if bytes.get(a..a + 5) != Some(&[0x48, 0x85, 0xc0, 0x0f, 0x85]) {
                    return err("selected body exact original branch test");
                }
                rel(at(&code, a + 3)?, M::Jne, target(yes)?, 6)?;
                rel(at(&code, a + 9)?, M::Jmp, target(no)?, 5)?;
                branches.extend([a + 3, a + 9]);
            }
            WideCallTail::Return => {
                let a = tail(5)?;
                if bytes.get(a..hi) != Some(&[0x48, 0x89, 0xec, 0x5d, 0xc3]) {
                    return err("selected body exact return epilogue");
                }
                epilogue.extend([a, a + 3, a + 4]);
            }
            WideCallTail::Dead => {
                if hi - lo != 2 || bytes.get(lo..hi) != Some(&[0x0f, 0x0b]) {
                    return err("selected body proof-dead block differs");
                }
            }
        }
    }
    let mut calls = BTreeSet::new();
    for call in &p.calls {
        let b = call.block;
        if b >= offsets.len()
            || matches!(s.tails[b], WideCallTail::Dead)
            || call.offset < offsets[b]
            || call.offset >= offsets.get(b + 1).copied().unwrap_or(end)
            || call.destination >= p.locals
            || call.arity > p.staging
            || !calls.insert(call.offset)
        {
            return err("selected body original call site geometry");
        }
        rel(at(&code, call.offset)?, M::Call, call.target, 5)?;
        if store(at(&code, call.offset + 5)?, used)? != (call.destination, R::RAX) {
            return err("selected body exact destination store");
        }
        let mut next = call.offset;
        for (n, &reg) in ARG.iter().take(call.arity).enumerate().rev() {
            let (&off, i) = code
                .range(..next)
                .next_back()
                .ok_or("selected body staged argument load absent")?;
            if i.next_ip() != base + next as u64
                || load(i, used)? != (p.locals + p.scratch + n, reg)
            {
                return err("selected body exact staged load/argument order");
            }
            next = off;
        }
    }
    for (&off, i) in code.range(pc..) {
        if branches.contains(&off) || epilogue.contains(&off) || calls.contains(&off) {
            continue;
        }
        let m = i.mnemonic();
        if branch(i)
            || matches!(
                m,
                M::Ret | M::Call | M::Pop | M::Push | M::Syscall | M::Int | M::Int1 | M::Int3
            )
        {
            return err("selected body unexpected control/effect instruction");
        }
        if i.op0_kind() == K::Memory {
            store(i, used)?;
        } else if i.op1_kind() == K::Memory {
            load(i, used)?;
        } else if !(matches!(m, M::Ud2)
            || m == M::Mov
                && word_reg(i, 0).is_some()
                && (word_reg(i, 1).is_some() || i.op1_kind() == K::Immediate64)
            || matches!(
                m,
                M::Add | M::Sub | M::Imul | M::And | M::Or | M::Xor | M::Cmp | M::Test
            ) && word_reg(i, 0).is_some()
                && word_reg(i, 1).is_some()
            || matches!(
                m,
                M::Setb | M::Setae | M::Sete | M::Setne | M::Setbe | M::Seta
            ) && matches!(i.op0_register(), R::AL | R::CL)
            || m == M::Movzx
                && matches!(
                    (i.op0_register(), i.op1_register()),
                    (R::RAX, R::AL) | (R::RCX, R::CL)
                )
            || wide_word_instruction(i, &bytes[off..off + i.len()]))
        {
            return err("selected body unsupported instruction");
        }
        if m == M::Ud2
            && Some(off) != s.width.trap_offset
            && !s
                .tails
                .iter()
                .enumerate()
                .any(|(i, t)| matches!(t, WideCallTail::Dead) && offsets[i] == off)
        {
            return err("selected body unexpected trap");
        }
    }
    Ok(())
}
