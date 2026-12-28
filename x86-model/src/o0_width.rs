//! Independent static guard observation for private single-root O0 widths.
//! Uses the existing decoder and does not add any instruction admission or
//! host execution to the existing model.
use super::{Cpu, Image, Instruction, K, M, R, err};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WidthCompare {
    Below,
    Above,
    BelowEq,
    AboveEq,
    Less,
    Greater,
    LessEq,
    GreaterEq,
    Equal,
    NotEqual,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WidthGuardKind {
    Add,
    Sub,
    Mul,
    Shift {
        bits: u32,
        left: bool,
        signed: bool,
    },
    Division {
        signed: bool,
        min: u64,
        remainder: bool,
    },
    Neg {
        min: u64,
    },
    Cast {
        source_signed: bool,
        lower: Option<u64>,
        upper: Option<u64>,
    },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WidthGuardRegion {
    pub start: usize,
    pub end: usize,
    pub kind: WidthGuardKind,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WidthGuardPlan {
    pub frame_bytes: usize,
    pub block_offsets: Vec<usize>,
    pub trap_offset: Option<usize>,
    pub guards: Vec<WidthGuardRegion>,
}
const HEADER: usize = 176;
const START: usize = 17;
const LOAD: u64 = 0x400000;
const BODY: u64 = LOAD + (HEADER + START) as u64;
fn envelope(bytes: &[u8]) -> Result<(), String> {
    if !(HEADER + START + 1..=1024 * 1024).contains(&bytes.len()) {
        return err("width ELF bound");
    }
    let mut h = [0; HEADER];
    let mut put = |at: usize, bits: &[u8]| h[at..at + bits.len()].copy_from_slice(bits);
    put(0, b"\x7fELF\x02\x01\x01");
    put(16, &2u16.to_le_bytes());
    put(18, &62u16.to_le_bytes());
    put(20, &1u32.to_le_bytes());
    put(24, &(LOAD + HEADER as u64).to_le_bytes());
    put(32, &64u64.to_le_bytes());
    put(52, &64u16.to_le_bytes());
    put(54, &56u16.to_le_bytes());
    put(56, &2u16.to_le_bytes());
    put(64, &1u32.to_le_bytes());
    put(68, &5u32.to_le_bytes());
    put(80, &LOAD.to_le_bytes());
    put(88, &LOAD.to_le_bytes());
    put(96, &(bytes.len() as u64).to_le_bytes());
    put(104, &(bytes.len() as u64).to_le_bytes());
    put(112, &4096u64.to_le_bytes());
    put(120, &0x6474e551u32.to_le_bytes());
    put(124, &6u32.to_le_bytes());
    put(168, &16u64.to_le_bytes());
    if bytes[..HEADER] != h
        || bytes[HEADER..HEADER + START]
            != [
                0xe8, 12, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
            ]
    {
        return err("width ELF/header/startup differs");
    }
    Ok(())
}
fn cond(m: M) -> Option<WidthCompare> {
    Some(match m {
        M::Jb => WidthCompare::Below,
        M::Ja => WidthCompare::Above,
        M::Jbe => WidthCompare::BelowEq,
        M::Jae => WidthCompare::AboveEq,
        M::Jl => WidthCompare::Less,
        M::Jg => WidthCompare::Greater,
        M::Jle => WidthCompare::LessEq,
        M::Jge => WidthCompare::GreaterEq,
        M::Je => WidthCompare::Equal,
        M::Jne => WidthCompare::NotEqual,
        _ => return None,
    })
}
fn imm(i: &Instruction, reg: R, v: u64) -> bool {
    i.mnemonic() == M::Mov
        && i.op_count() == 2
        && i.op0_kind() == K::Register
        && i.op0_register() == reg
        && i.op1_kind() == K::Immediate64
        && i.immediate64() == v
}
fn regs(i: &Instruction, m: M, a: R, b: R) -> bool {
    i.mnemonic() == m
        && i.op_count() == 2
        && i.op0_kind() == K::Register
        && i.op1_kind() == K::Register
        && i.op0_register() == a
        && i.op1_register() == b
}
fn trap_conditions(
    region: &[Instruction],
    trap: Option<u64>,
) -> Result<Vec<(usize, WidthCompare)>, String> {
    let mut out = vec![];
    for (n, i) in region.iter().enumerate() {
        if trap.is_some()
            && (cond(i.mnemonic()).is_some() || i.mnemonic() == M::Jmp)
            && Some(Cpu::target(i)?) == trap
        {
            out.push((
                n,
                cond(i.mnemonic()).ok_or("width unconditional guard trap branch")?,
            ));
        }
    }
    Ok(out)
}
fn bound(region: &[Instruction], j: usize, constant: u64, value: R, temp: R) -> bool {
    j >= 2 && imm(&region[j - 2], temp, constant) && regs(&region[j - 1], M::Cmp, value, temp)
}
pub(super) fn guard(
    region: &[Instruction],
    kind: WidthGuardKind,
    trap: Option<u64>,
) -> Result<(), String> {
    use WidthCompare::*;
    let jumps = trap_conditions(region, trap)?;
    let branches = region
        .iter()
        .filter(|i| cond(i.mnemonic()).is_some() || i.mnemonic() == M::Jmp)
        .count();
    let extra = usize::from(matches!(
        kind,
        WidthGuardKind::Division { signed: true, .. }
    ));
    if branches != jumps.len() + extra {
        return err("width unexpected internal branch bypassing guard");
    }
    let ops = region.iter().map(|i| i.mnemonic()).collect::<Vec<_>>();
    let one = |m: M| ops.iter().filter(|&&a| a == m).count() == 1;
    match kind {
        WidthGuardKind::Add | WidthGuardKind::Sub | WidthGuardKind::Mul => {
            let m = match kind {
                WidthGuardKind::Add => M::Add,
                WidthGuardKind::Sub => M::Sub,
                _ => M::Imul,
            };
            if !jumps.is_empty() || !one(m) {
                return err("proof-only arithmetic machine operation differs");
            }
        }
        WidthGuardKind::Shift { bits, left, signed } => {
            let m = if left {
                M::Shl
            } else if signed {
                M::Sar
            } else {
                M::Shr
            };
            if !(1..=64).contains(&bits)
                || !matches!(jumps.as_slice(),[(j,AboveEq)] if bound(region,*j,u64::from(bits),R::RCX,R::RAX))
                || !one(m)
            {
                return err("width shift count guard or signed instruction differs");
            }
        }
        WidthGuardKind::Division {
            signed,
            min,
            remainder,
        } => {
            let m = if signed { M::Idiv } else { M::Div };
            let zero = |j: usize| {
                j >= 1
                    && (regs(&region[j - 1], M::Test, R::RCX, R::RCX)
                        || bound(region, j, 0, R::RCX, R::RAX))
            };
            if !one(m)
                || if signed {
                    !matches!(jumps.as_slice(),[(a,Equal),(b,Equal)] if zero(*a) && bound(region,*b,min,R::RAX,R::RCX))
                        || !region.iter().enumerate().any(|(i, j)| {
                            cond(j.mnemonic()) == Some(NotEqual)
                                && bound(region, i, u64::MAX, R::RCX, R::RAX)
                                && Cpu::target(j).is_ok_and(|t| {
                                    region.get(jumps[1].0 + 1).is_some_and(|restore| {
                                        imm(restore, R::RCX, u64::MAX) && t == restore.next_ip()
                                    })
                                })
                        })
                        || !one(M::Cqo)
                } else {
                    !matches!(jumps.as_slice(),[(a,Equal)] if zero(*a))
                }
            {
                return err("width division zero/signed min guard or instruction differs");
            }
            if remainder
                != region
                    .last()
                    .is_some_and(|i| regs(i, M::Mov, R::RAX, R::RDX))
            {
                return err("width remainder return lane differs");
            }
        }
        WidthGuardKind::Neg { min } => {
            if !matches!(jumps.as_slice(),[(j,Equal)] if bound(region,*j,min,R::RAX,R::RCX))
                || !matches!(region.get(region.len().saturating_sub(3)..), Some([a,b,c]) if regs(a,M::Mov,R::RCX,R::RAX) && imm(b,R::RAX,0) && regs(c,M::Sub,R::RAX,R::RCX))
            {
                return err("width checked negation minimum guard differs");
            }
        }
        WidthGuardKind::Cast {
            source_signed,
            lower,
            upper,
        } => {
            let mut required = vec![];
            if let Some(v) = lower {
                required.push((v, if source_signed { Less } else { Below }));
            }
            if let Some(v) = upper {
                required.push((v, if source_signed { Greater } else { Above }));
            }
            if jumps.len() != required.len()
                || !jumps
                    .iter()
                    .zip(required)
                    .all(|((j, c), (v, w))| *c == w && bound(region, *j, v, R::RAX, R::RCX))
            {
                return err("width exact cast bound guard differs");
            }
        }
    }
    Ok(())
}

/// Authenticate exact actual instruction regions and source-derived guard
/// kinds before the independently modeled final value is compared. This
/// observation is static only; no emitted image is ever launched here.
#[doc(hidden)]
pub fn check_closed_o0_width_guards(bytes: &[u8], plan: &WidthGuardPlan) -> Result<(), String> {
    check_width_guards_with_ingress_and_dispatch(bytes, plan, &[], &[])
}
/// Opt-in actual checked-scalar body inspection. Only the exact ordered
/// caller ingress stores are granted additional register/positive stack
/// operands; the existing width body restrictions remain unchanged.
#[doc(hidden)]
pub fn check_selected_o0_width_guards(
    bytes: &[u8],
    plan: &WidthGuardPlan,
    parameters: &[usize],
) -> Result<(), String> {
    check_width_guards_with_ingress_and_dispatch(bytes, plan, parameters, &[])
}
// Only the separate Copy dispatch observer supplies independently authenticated trap PCs.
pub(super) fn check_width_with_dispatch_traps(
    bytes: &[u8],
    plan: &WidthGuardPlan,
    dispatch_traps: &[usize],
) -> Result<(), String> {
    check_width_guards_with_ingress_and_dispatch(bytes, plan, &[], dispatch_traps)
}
fn check_width_guards_with_ingress_and_dispatch(
    bytes: &[u8],
    plan: &WidthGuardPlan,
    parameters: &[usize],
    dispatch_traps: &[usize],
) -> Result<(), String> {
    envelope(bytes)?;
    let total = bytes.len() - HEADER - START;
    if plan.frame_bytes > 2048
        || !plan.frame_bytes.is_multiple_of(16)
        || plan.block_offsets.is_empty()
        || plan.block_offsets.len() > 256
        || plan.guards.len() > 16_384
    {
        return err("width witness bounds");
    }
    let payload = &bytes[HEADER + START..];
    let mut prefix = vec![0x55, 0x48, 0x89, 0xe5];
    if plan.frame_bytes != 0 {
        prefix.extend([0x48, 0x81, 0xec]);
        prefix.extend((plan.frame_bytes as u32).to_le_bytes());
    }
    if parameters.len() > 8 {
        return err("width selected ingress arity bound");
    }
    let mut formal = BTreeSet::new();
    for (position, &local) in parameters.iter().enumerate() {
        if !formal.insert(local) || local >= plan.frame_bytes / 8 {
            return err("width selected ingress formal extent/duplicate");
        }
        let disp =
            -i32::try_from((local + 1) * 8).map_err(|_| "width selected ingress displacement")?;
        let register = match position {
            0 => 7,
            1 => 6,
            2 => 2,
            3 => 1,
            4 => 8,
            5 => 9,
            6 | 7 => {
                // Exactly read the external seventh/eighth word, never saved
                // RBP, return PC or any other positive frame address.
                prefix.extend([0x48, 0x8b, 0x85, 16 + ((position - 6) * 8) as u8, 0, 0, 0]);
                0
            }
            _ => return err("width selected ingress ordinal"),
        };
        prefix.extend([
            0x48 | ((register >> 3) << 2),
            0x89,
            0x85 | ((register & 7) << 3),
        ]);
        prefix.extend(disp.to_le_bytes());
    }
    if !payload.starts_with(&prefix) {
        return err("width exact frame prologue differs");
    }
    let image = Image::new(bytes, None)?;
    let mut code = BTreeMap::new();
    let mut pc = BODY;
    while pc < BODY + total as u64 {
        let i = image.instr(pc)?;
        if i.next_ip() <= pc || i.next_ip() > BODY + total as u64 || code.insert(pc, i).is_some() {
            return err("width instruction extent differs");
        }
        pc = i.next_ip();
    }
    let trap = if let Some(at) = plan.trap_offset {
        if at.checked_add(2) != Some(total) {
            return err("width common guard trap extent differs");
        }
        let p = BODY + at as u64;
        if code.get(&p).is_none_or(|i| i.mnemonic() != M::Ud2) {
            return err("width common guard trap differs");
        }
        Some(p)
    } else {
        None
    };
    let mut blocks = BTreeSet::new();
    for &at in &plan.block_offsets {
        if at < prefix.len()
            || at >= total
            || !code.contains_key(&(BODY + at as u64))
            || !blocks.insert(at)
            || Some(at) == plan.trap_offset
        {
            return err("width exact block boundary differs");
        }
    }
    let mut guard_branches = BTreeSet::new();
    let mut ends = 0;
    for region in &plan.guards {
        if region.start < ends
            || region.start > region.end
            || region.end > total
            || (region.start < region.end && !code.contains_key(&(BODY + region.start as u64)))
            || (region.end < total && !code.contains_key(&(BODY + region.end as u64)))
        {
            return err("width guarded action region overlaps or not instruction aligned");
        }
        ends = region.end;
        let actual = code
            .range(BODY + region.start as u64..BODY + region.end as u64)
            .map(|(_, i)| *i)
            .collect::<Vec<_>>();
        if actual
            .iter()
            .any(|i| i.next_ip() > BODY + region.end as u64)
        {
            return err("width action crosses exact guard metadata region");
        }
        guard(&actual, region.kind, trap)?;
        for (j, _) in trap_conditions(&actual, trap)? {
            guard_branches.insert(actual[j].ip());
        }
    }
    for &offset in dispatch_traps {
        let pc = BODY + offset as u64;
        let i = code.get(&pc).ok_or("dispatch trap branch not decoded")?;
        if trap.is_none() || Some(Cpu::target(i)?) != trap || !guard_branches.insert(pc) {
            return err("dispatch trap branch identity differs");
        }
    }
    if trap.is_some() == guard_branches.is_empty() {
        return err("width shared guard trap witness incomplete");
    }
    let body_start = BODY + prefix.len() as u64;
    fn scratch(r: R) -> bool {
        matches!(
            r,
            R::RAX | R::RCX | R::RDX | R::EAX | R::ECX | R::AX | R::CX | R::AL | R::CL
        )
    }
    let mut epilogue = BTreeSet::new();
    for (&pc, i) in &code {
        if i.mnemonic() == M::Ret {
            let at = usize::try_from(pc - BODY).map_err(|_| "width return extent")?;
            if at < 4
                || payload.get(at - 4..at + 1) != Some(&[0x48, 0x89, 0xec, 0x5d, 0xc3][..])
                || !code.contains_key(&(pc - 4))
                || !code.contains_key(&(pc - 1))
            {
                return err("width return epilogue differs");
            }
            epilogue.extend([pc - 4, pc - 1, pc]);
        }
    }
    for (&pc, i) in &code {
        if pc >= body_start && !epilogue.contains(&pc) {
            // No new general x86 admission. The width fixture's closed
            // register and stack subset is inspected independently.
            let m = i.mnemonic();
            let memory = i.op0_kind() == K::Memory || i.op1_kind() == K::Memory;
            if memory {
                let offset = i.memory_displacement64() as i64;
                if m != M::Mov
                    || i.memory_base() != R::RBP
                    || i.memory_index() != R::None
                    || i.memory_size().size() != 8
                    || offset >= 0
                    || offset % 8 != 0
                    || offset.unsigned_abs() > plan.frame_bytes as u64
                {
                    return err("width explicit memory operand outside own frame");
                }
            } else if !matches!(
                m,
                M::Mov
                    | M::Movsx
                    | M::Movzx
                    | M::Movsxd
                    | M::Add
                    | M::Sub
                    | M::Imul
                    | M::And
                    | M::Or
                    | M::Xor
                    | M::Cmp
                    | M::Test
                    | M::Shl
                    | M::Shr
                    | M::Sar
                    | M::Cqo
                    | M::Idiv
                    | M::Div
                    | M::Setb
                    | M::Setae
                    | M::Sete
                    | M::Setne
                    | M::Setbe
                    | M::Seta
                    | M::Setl
                    | M::Setge
                    | M::Setle
                    | M::Setg
                    | M::Jmp
                    | M::Ud2
            ) && cond(m).is_none()
            {
                return Err(format!("width unsupported body instruction {:?}", i.code()));
            }
            for k in 0..i.op_count() {
                if i.op_kind(k) == K::Register && !scratch(i.op_register(k)) {
                    return err("width explicit register outside scalar scratch ABI");
                }
            }
        }
        if matches!(
            i.mnemonic(),
            M::Call | M::Syscall | M::Int | M::Int1 | M::Int3
        ) {
            return err("width unsupported function effect or call");
        }
        if cond(i.mnemonic()).is_some() || i.mnemonic() == M::Jmp {
            let target = Cpu::target(i)?;
            if target < BODY + prefix.len() as u64
                || !code.contains_key(&target)
                || (Some(target) == trap && !guard_branches.contains(&pc))
            {
                return err("width unbound branch/guard trap target");
            }
        }
    }
    Ok(())
}
