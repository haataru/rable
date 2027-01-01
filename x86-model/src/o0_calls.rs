//! Independent opt-in observation of private O0 scalar direct-call images.
//! No generic decoder extension, host calls or foreign codegen metadata.
use super::{
    Cpu, ElfObservation, Flags, Image, Instruction, K, M, R, Reg, STACK_LOW, STACK_TOP, err,
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum O0WordKind {
    U64,
    Bool,
    U8,
    U16,
    U32,
    I8,
    I16,
    I32,
    I64,
}
impl O0WordKind {
    pub(super) fn canonical(self, w: u64) -> bool {
        match self {
            Self::U64 | Self::I64 => true,
            Self::Bool => w <= 1,
            Self::U8 => w <= u8::MAX as u64,
            Self::U16 => w <= u16::MAX as u64,
            Self::U32 => w <= u32::MAX as u64,
            Self::I8 => w == w as i8 as u64,
            Self::I16 => w == w as i16 as u64,
            Self::I32 => w == w as i32 as u64,
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct O0CallSiteId {
    pub caller: usize,
    pub block: usize,
    pub statement: usize,
    pub callee: usize,
    pub destination: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum O0CallEvent {
    Enter {
        activation: usize,
        parent: Option<usize>,
        function: usize,
        site: Option<O0CallSiteId>,
        args: Vec<u64>,
    },
    Return {
        activation: usize,
        value: u64,
    },
    Destination {
        activation: usize,
        site: O0CallSiteId,
        value: u64,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct O0MachineFunction {
    pub function: usize,
    pub start: usize,
    pub end: usize,
    pub frame_bytes: usize,
    pub locals: Vec<O0WordKind>,
    pub scratch_words: usize,
    pub staging_words: usize,
    pub parameters: Vec<usize>,
    pub result: O0WordKind,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct O0MachineCall {
    pub site: O0CallSiteId,
    pub offset: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct O0MachinePlan {
    pub root: usize,
    pub functions: Vec<O0MachineFunction>,
    pub calls: Vec<O0MachineCall>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct O0MachineObservation {
    pub elf: ElfObservation,
    pub events: Vec<O0CallEvent>,
    pub max_depth: usize,
    pub max_stack_bytes: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WideCallTail {
    Jump(usize),
    Branch(usize, usize),
    Return,
    Dead,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WideCallFunction {
    pub function: usize,
    pub entry: usize,
    pub width: super::o0_width::WidthGuardPlan,
    pub tails: Vec<WideCallTail>,
}
pub(super) fn wide_word_instruction(i: &Instruction, raw: &[u8]) -> bool {
    // Additional exact forms emitted by the finite-width encoder only.
    matches!(
        raw,
        [0x48, 0x0f, 0xb6, 0xc0]
            | [0x48, 0x0f, 0xbe, 0xc0]
            | [0x48, 0x0f, 0xb7, 0xc0]
            | [0x48, 0x0f, 0xbf, 0xc0]
            | [0x89, 0xc0]
            | [0x48, 0x63, 0xc0]
            | [0x48, 0xd3, 0xe0]
            | [0x48, 0xd3, 0xe8]
            | [0x48, 0xd3, 0xf8]
            | [0x48, 0x99]
            | [0x48, 0xf7, 0xf1]
            | [0x48, 0xf7, 0xf9]
            | [0x0f, 0x9c..=0x9f, 0xc0 | 0xc1]
    ) && !matches!(i.op0_kind(), K::Memory)
        && !matches!(i.op1_kind(), K::Memory)
}
fn wide_catalog(
    bytes: &[u8],
    cat: &Catalog<'_>,
    plan: &O0MachinePlan,
    wide: &[WideCallFunction],
) -> Result<(), String> {
    let mut ids = BTreeSet::new();
    if wide.len() != plan.functions.len() {
        return err("wide call function guard extent");
    }
    for w in wide {
        if !ids.insert(w.function) {
            return err("wide call duplicate guard function");
        }
        let f = cat
            .functions
            .get(&w.function)
            .ok_or("wide call function absent")?;
        let base = BODY + f.start as u64;
        let size = f.end - f.start;
        let offsets = &w.width.block_offsets;
        if w.width.frame_bytes != f.frame_bytes
            || offsets.len() != w.tails.len()
            || offsets.is_empty()
            || w.entry >= offsets.len()
            || offsets.windows(2).any(|p| p[0] >= p[1])
        {
            return err("wide call block geometry");
        }
        let end = w.width.trap_offset.unwrap_or(size);
        if end > size
            || offsets
                .iter()
                .any(|&p| p >= end || !cat.instructions.contains_key(&(base + p as u64)))
        {
            return err("wide call block boundary");
        }
        let trap = if let Some(at) = w.width.trap_offset {
            if at + 2 != size || bytes_at(bytes, base + at as u64, 2)? != [0x0f, 0x0b] {
                return err("wide call trap boundary");
            }
            Some(base + at as u64)
        } else {
            None
        };
        let j = cat
            .instructions
            .get(&cat.prologue[&f.function])
            .ok_or("wide call original entry jump")?;
        if j.mnemonic() != M::Jmp
            || j.len() != 5
            || Cpu::target(j)? != base + offsets[w.entry] as u64
            || j.next_ip() != base + offsets[0] as u64
        {
            return err("wide call original entry jump differs");
        }
        let mut branches = BTreeSet::from([j.ip()]);
        let mut previous = 0;
        for g in &w.width.guards {
            if g.start < previous
                || g.start > g.end
                || g.end > end
                || !offsets.iter().enumerate().any(|(i, &lo)| {
                    lo <= g.start && g.end <= offsets.get(i + 1).copied().unwrap_or(end)
                })
            {
                return err("wide call guard region geometry");
            }
            previous = g.end;
            let a = base + g.start as u64;
            let b = base + g.end as u64;
            if !cat.instructions.contains_key(&a) || !cat.instructions.contains_key(&b) {
                return err("wide call guard not decoded boundary");
            }
            let actual = cat
                .instructions
                .range(a..b)
                .map(|(_, i)| *i)
                .collect::<Vec<_>>();
            if actual.last().is_some_and(|i| i.next_ip() != b) {
                return err("wide call guard incomplete decoded region");
            }
            super::o0_width::guard(&actual, g.kind, trap)?;
            for i in actual {
                if matches!(
                    i.mnemonic(),
                    M::Jmp
                        | M::Jb
                        | M::Jae
                        | M::Je
                        | M::Jne
                        | M::Jbe
                        | M::Ja
                        | M::Jl
                        | M::Jge
                        | M::Jle
                        | M::Jg
                ) {
                    branches.insert(i.ip());
                }
            }
        }
        let target = |b: usize| {
            offsets
                .get(b)
                .map(|&at| base + at as u64)
                .ok_or("wide call CFG edge absent")
        };
        for (i, t) in w.tails.iter().enumerate() {
            let lo = base + offsets[i] as u64;
            let hi = base + offsets.get(i + 1).copied().unwrap_or(end) as u64;
            let length = hi - lo;
            let last = |n: u64| {
                if length >= n {
                    cat.instructions
                        .get(&(hi - n))
                        .ok_or("wide call tail instruction absent")
                } else {
                    Err("wide call tail extent")
                }
            };
            match *t {
                WideCallTail::Jump(to) => {
                    let j = last(5)?;
                    if j.mnemonic() != M::Jmp || j.len() != 5 || Cpu::target(j)? != target(to)? {
                        return err("wide call original jump differs");
                    }
                    branches.insert(j.ip());
                }
                WideCallTail::Branch(yes, no) => {
                    let t = last(14)?;
                    let j = last(11)?;
                    let e = last(5)?;
                    if bytes_at(bytes, t.ip(), 5)? != [0x48, 0x85, 0xc0, 0x0f, 0x85]
                        || j.len() != 6
                        || e.mnemonic() != M::Jmp
                        || e.len() != 5
                        || Cpu::target(j)? != target(yes)?
                        || Cpu::target(e)? != target(no)?
                    {
                        return err("wide call original branch differs");
                    }
                    branches.extend([j.ip(), e.ip()]);
                }
                WideCallTail::Return => {
                    let i = last(5)?;
                    if bytes_at(bytes, i.ip(), 5)? != [0x48, 0x89, 0xec, 0x5d, 0xc3] {
                        return err("wide call original return differs");
                    }
                }
                WideCallTail::Dead => {
                    if length != 2 || bytes_at(bytes, lo, 2)? != [0x0f, 0x0b] {
                        return err("wide call proof-dead block differs");
                    }
                }
            }
        }
        for (&pc, i) in cat
            .instructions
            .range(cat.prologue[&f.function]..base + size as u64)
        {
            if matches!(
                i.mnemonic(),
                M::Jmp
                    | M::Jb
                    | M::Jae
                    | M::Je
                    | M::Jne
                    | M::Jbe
                    | M::Ja
                    | M::Jl
                    | M::Jge
                    | M::Jle
                    | M::Jg
            ) && !branches.contains(&pc)
            {
                return err("wide call branch outside original CFG and guard regions");
            }
        }
        for c in plan.calls.iter().filter(|c| c.site.caller == f.function) {
            let b = c.site.block;
            if b >= offsets.len()
                || matches!(w.tails[b], WideCallTail::Dead)
                || c.offset < f.start + offsets[b]
                || c.offset >= f.start + offsets.get(b + 1).copied().unwrap_or(end)
            {
                return err("wide call PC outside original source block");
            }
        }
    }
    Ok(())
}

const HEADER: usize = 176;
const START: usize = 17;
const BASE: u64 = 0x400000 + HEADER as u64;
const BODY: u64 = BASE + START as u64;
const ARG: [R; 6] = [R::RDI, R::RSI, R::RDX, R::RCX, R::R8, R::R9];
const SAVED: [R; 6] = [R::RBX, R::RBP, R::R12, R::R13, R::R14, R::R15];
pub(super) fn header(bytes: &[u8]) -> Result<(), String> {
    if !(HEADER + START + 1..=1024 * 1024).contains(&bytes.len()) {
        return err("O0 call ELF size bound");
    }
    let mut h = [0; HEADER];
    let mut put = |at: usize, bits: &[u8]| h[at..at + bits.len()].copy_from_slice(bits);
    put(0, b"\x7fELF\x02\x01\x01");
    put(16, &2u16.to_le_bytes());
    put(18, &62u16.to_le_bytes());
    put(20, &1u32.to_le_bytes());
    put(24, &BASE.to_le_bytes());
    put(32, &64u64.to_le_bytes());
    put(52, &64u16.to_le_bytes());
    put(54, &56u16.to_le_bytes());
    put(56, &2u16.to_le_bytes());
    put(64, &1u32.to_le_bytes());
    put(68, &5u32.to_le_bytes());
    put(80, &0x400000u64.to_le_bytes());
    put(88, &0x400000u64.to_le_bytes());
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
        return err("O0 call exact ELF/startup differs");
    }
    Ok(())
}
#[derive(Clone, Copy)]
enum StackTransport {
    Register6,
    Stack8,
    Stack32,
}
impl StackTransport {
    const fn limit(self) -> usize {
        match self {
            Self::Register6 => 6,
            Self::Stack8 => 8,
            Self::Stack32 => 32,
        }
    }
}
fn slots(f: &O0MachineFunction, transport: StackTransport) -> Result<usize, String> {
    let n = f
        .locals
        .len()
        .checked_add(f.scratch_words)
        .and_then(|n| n.checked_add(f.staging_words))
        .ok_or("O0 slot count overflow")?;
    let limit = transport.limit();
    let outgoing = f.staging_words.saturating_sub(6);
    let extent = n.checked_add(outgoing).ok_or("O0 outgoing extent")?;
    if extent > 256 || f.staging_words > limit || f.frame_bytes != (extent * 8).next_multiple_of(16)
    {
        return err("O0 exact frame geometry differs");
    }
    Ok(n)
}
fn outgoing_slot(
    f: &O0MachineFunction,
    ordinal: usize,
    transport: StackTransport,
) -> Result<usize, String> {
    let n = slots(f, transport)?;
    if transport.limit() <= 6 || ordinal < 6 || ordinal >= f.staging_words {
        return err("O0 outgoing stack ordinal outside reserved bank");
    }
    let slot = (f.frame_bytes / 8)
        .checked_sub(1 + ordinal - 6)
        .ok_or("O0 outgoing stack underflow")?;
    if slot < n {
        return err("O0 outgoing stack bank aliases staging");
    }
    Ok(slot)
}
fn data_reg(r: R) -> bool {
    matches!(
        r,
        R::RAX | R::RCX | R::RDI | R::RSI | R::RDX | R::R8 | R::R9
    )
}
pub(super) fn word_reg(i: &Instruction, k: u32) -> Option<R> {
    (i.op_kind(k) == K::Register && data_reg(i.op_register(k))).then(|| i.op_register(k))
}
pub(super) fn memory_slot(i: &Instruction, n: usize) -> Result<usize, String> {
    if i.memory_base() != R::RBP
        || i.memory_index() != R::None
        || i.memory_size().size() != 8
        || i.memory_displ_size() != 8 && i.memory_displ_size() != 4
    {
        return err("O0 memory operand not exact frame word");
    }
    let d = i.memory_displacement64() as i64;
    if d >= 0 || d % 8 != 0 {
        return err("O0 memory not negative aligned frame slot");
    }
    let idx = usize::try_from(d.unsigned_abs() / 8 - 1).map_err(|_| "O0 slot index overflow")?;
    if idx >= n {
        return err("O0 memory access outside live slots (including padding)");
    }
    Ok(idx)
}
pub(super) fn store(i: &Instruction, n: usize) -> Result<(usize, R), String> {
    if i.mnemonic() != M::Mov || i.op0_kind() != K::Memory {
        return err("O0 expected exact frame store");
    }
    Ok((
        memory_slot(i, n)?,
        word_reg(i, 1).ok_or("O0 frame store source differs")?,
    ))
}
pub(super) fn load(i: &Instruction, n: usize) -> Result<(usize, R), String> {
    if i.mnemonic() != M::Mov || i.op1_kind() != K::Memory {
        return err("O0 expected exact frame load");
    }
    Ok((
        memory_slot(i, n)?,
        word_reg(i, 0).ok_or("O0 frame load destination differs")?,
    ))
}
fn bytes_at(bytes: &[u8], pc: u64, len: usize) -> Result<&[u8], String> {
    let at = usize::try_from(pc.checked_sub(0x400000).ok_or("O0 PC before image")?)
        .map_err(|_| "O0 PC overflow")?;
    bytes
        .get(at..at.checked_add(len).ok_or("O0 byte extent overflow")?)
        .ok_or("O0 bytes outside retained image".into())
}
struct Catalog<'a> {
    functions: BTreeMap<usize, &'a O0MachineFunction>,
    instructions: BTreeMap<u64, Instruction>,
    calls: BTreeMap<u64, O0CallSiteId>,
    prologue: BTreeMap<usize, u64>,
    transport: StackTransport,
    ingress: BTreeMap<u64, usize>,
    outgoing: BTreeMap<u64, (usize, usize)>,
    transport_interior: BTreeSet<u64>,
}
fn catalog<'a>(
    bytes: &[u8],
    image: &Image<'_>,
    plan: &'a O0MachinePlan,
    wide: bool,
    selected_ids: Option<&[usize]>,
    transport: StackTransport,
) -> Result<Catalog<'a>, String> {
    header(bytes)?;
    // Ordinary stack32 is explicitly exposed through its own closed-wide
    // observer. The selected-only stack8 gate and old narrow/6-word observers
    // remain unchanged; ordinary observers still require dense original IDs.
    if transport.limit() > 6 && (!wide || (selected_ids.is_none() && transport.limit() != 32)) {
        return err("stack transport outside explicit wide observer");
    }
    let limit = transport.limit();
    let total = bytes.len() - HEADER - START;
    if !(2..=16).contains(&plan.functions.len()) || plan.calls.len() > 4096 || image.entry != BASE {
        return err("O0 call catalog bounds");
    }
    let mut c = Catalog {
        functions: BTreeMap::new(),
        instructions: BTreeMap::new(),
        calls: BTreeMap::new(),
        prologue: BTreeMap::new(),
        transport,
        ingress: BTreeMap::new(),
        outgoing: BTreeMap::new(),
        transport_interior: BTreeSet::new(),
    };
    // Closed ordinary observers retain the identical contiguous source ID
    // catalog. Only the distinct selected-wide data-model entry supplies a
    // canonical bounded original closure identity set, independently derived
    // from sealed source by codegen. No source remapping or address aliases.
    let original_ids = if let Some(selected) = selected_ids {
        if !wide
            || selected.len() != plan.functions.len()
            || selected.windows(2).any(|p| p[0] >= p[1])
            || selected.last().is_none_or(|&id| id >= 16)
            || selected.binary_search(&plan.root).is_err()
        {
            return err("O0 selected original source ID catalog differs");
        }
        selected.to_vec()
    } else {
        (0..plan.functions.len()).collect()
    };
    let order =
        std::iter::once(plan.root).chain(original_ids.into_iter().filter(|&id| id != plan.root));
    if !plan.functions.iter().map(|f| f.function).eq(order) {
        return err("O0 original function identity/order differs");
    }
    let mut edge = 0;
    for f in &plan.functions {
        let n = slots(f, transport)?;
        if !wide
            && f.locals
                .iter()
                .chain(std::iter::once(&f.result))
                .any(|k| !matches!(k, O0WordKind::U64 | O0WordKind::Bool))
        {
            return err("old O0 call narrow word profile");
        }
        let mut ps = BTreeSet::new();
        if f.start != edge
            || f.end <= f.start
            || f.end > total
            || f.parameters.len() > limit
            || f.parameters
                .iter()
                .any(|&p| p >= f.locals.len() || !ps.insert(p))
            || c.functions.insert(f.function, f).is_some()
        {
            return err("O0 invalid function/parameter range");
        }
        if f.function == plan.root && !f.parameters.is_empty() {
            return err("O0 root must be parameterless");
        }
        edge = f.end;
        let lo = BODY + f.start as u64;
        let hi = BODY + f.end as u64;
        let mut pc = lo;
        let mut prefix = vec![0x55, 0x48, 0x89, 0xe5];
        if f.frame_bytes != 0 {
            prefix.extend([0x48, 0x81, 0xec]);
            prefix.extend((f.frame_bytes as u32).to_le_bytes());
        }
        if bytes_at(bytes, lo, prefix.len())? != prefix {
            return err("O0 function prologue differs");
        }
        // Every stored instruction is independently decoded, including dead traps.
        while pc < hi {
            let i = image.instr(pc)?;
            if i.next_ip() <= pc || i.next_ip() > hi || c.instructions.insert(pc, i).is_some() {
                return err("O0 invalid function instruction extent");
            }
            pc = i.next_ip();
        }
        if pc != hi {
            return err("O0 nonpartitioned function bytes");
        }
        pc = lo + prefix.len() as u64;
        for (&formal, &reg) in f.parameters.iter().zip(&ARG) {
            let i = c
                .instructions
                .get(&pc)
                .ok_or("O0 missing formal home instruction")?;
            if store(i, n)? != (formal, reg) {
                return err("O0 parameter home slot or register differs");
            }
            pc = i.next_ip();
        }
        for (ordinal, &formal) in f.parameters.iter().enumerate().skip(6) {
            let i = c
                .instructions
                .get(&pc)
                .ok_or("O0 stack ingress instruction absent")?;
            let displ = 16 + (ordinal - 6) * 8;
            let mut raw = [0x48, 0x8b, 0x85, 0, 0, 0, 0];
            raw[3..].copy_from_slice(&(displ as i32).to_le_bytes());
            if transport.limit() <= 6
                || bytes_at(bytes, pc, i.len())? != raw
                || i.mnemonic() != M::Mov
                || i.op0_register() != R::RAX
                || i.op1_kind() != K::Memory
                || i.memory_base() != R::RBP
                || i.memory_index() != R::None
                || i.memory_size().size() != 8
                || i.memory_displacement64() != displ as u64
                || c.ingress.insert(pc, ordinal).is_some()
            {
                return err("O0 exact stack ingress word differs");
            }
            pc = i.next_ip();
            let home = c
                .instructions
                .get(&pc)
                .ok_or("O0 stack formal home absent")?;
            if store(home, n)? != (formal, R::RAX) {
                return err("O0 stack formal home differs");
            }
            pc = home.next_ip();
        }
        c.prologue.insert(f.function, pc);
        if pc >= hi {
            return err("O0 function body absent");
        }
    }
    if edge != total {
        return err("O0 trailing text outside functions");
    }
    let mut ids = BTreeSet::new();
    for call in &plan.calls {
        let s = call.site;
        let f = c.functions.get(&s.caller).ok_or("O0 caller absent")?;
        let g = c.functions.get(&s.callee).ok_or("O0 callee absent")?;
        if s.callee == plan.root
            || s.destination >= f.locals.len()
            || f.locals[s.destination] != g.result
            || g.parameters.len() > f.staging_words
            || call.offset < f.start
            || call.offset >= f.end
            || !ids.insert((s.caller, s.block, s.statement))
        {
            return err("O0 invalid source call witness");
        }
        let pc = BODY + call.offset as u64;
        let i = c
            .instructions
            .get(&pc)
            .ok_or("O0 site not instruction boundary")?;
        if i.mnemonic() != M::Call
            || i.op0_kind() != K::NearBranch64
            || i.len() != 5
            || bytes_at(bytes, pc, 1)? != [0xe8]
            || Cpu::target(i)? != BODY + g.start as u64
            || c.calls.insert(pc, s).is_some()
        {
            return err("O0 direct CALL target/witness differs");
        }
        let post = c
            .instructions
            .get(&i.next_ip())
            .ok_or("O0 missing return destination store")?;
        if post.next_ip() > BODY + f.end as u64
            || store(post, slots(f, transport)?)? != (s.destination, R::RAX)
        {
            return err("O0 exact immediate return destination differs");
        }
        // Every argument is loaded from its own staging bank, in order,
        // immediately before the direct CALL. The decoder owns the operands.
        let mut next = pc;
        for (j, &reg) in ARG.iter().take(g.parameters.len()).enumerate().rev() {
            let (_, load_i) = c
                .instructions
                .range(..next)
                .next_back()
                .ok_or("O0 missing staged argument load")?;
            if load_i.next_ip() != next
                || load_i.ip() < c.prologue[&f.function]
                || load(load_i, slots(f, transport)?)?
                    != (f.locals.len() + f.scratch_words + j, reg)
            {
                return err("O0 argument staging/load order differs");
            }
            if transport.limit() > 6 && g.parameters.len() > 6 {
                c.transport_interior.insert(load_i.ip());
                c.transport_interior.insert(pc);
            }
            next = load_i.ip();
        }
        for ordinal in (6..g.parameters.len()).rev() {
            let (_, write) = c
                .instructions
                .range(..next)
                .next_back()
                .ok_or("O0 outgoing store absent")?;
            let slot = outgoing_slot(f, ordinal, transport)?;
            if write.next_ip() != next
                || write.ip() < c.prologue[&f.function]
                || store(write, f.frame_bytes / 8)? != (slot, R::RAX)
                || c.outgoing.insert(write.ip(), (ordinal, slot)).is_some()
            {
                return err("O0 outgoing bank store differs");
            }
            let (_, read) = c
                .instructions
                .range(..write.ip())
                .next_back()
                .ok_or("O0 outgoing stage load absent")?;
            if read.next_ip() != write.ip()
                || read.ip() < c.prologue[&f.function]
                || load(read, slots(f, transport)?)?
                    != (f.locals.len() + f.scratch_words + ordinal, R::RAX)
            {
                return err("O0 outgoing bank source differs");
            }
            c.transport_interior.insert(write.ip());
            c.transport_interior.insert(read.ip());
            next = read.ip();
        }
    }
    // Independent graph cycle/depth/reachability guard. No recursive host execution.
    fn walk(
        id: usize,
        plan: &O0MachinePlan,
        path: &mut Vec<usize>,
        seen: &mut BTreeSet<usize>,
        budget: &mut usize,
    ) -> Result<(), String> {
        if path.len() >= 8 || path.contains(&id) || *budget == 0 {
            return err("O0 graph cyclic/depth/work bound");
        }
        *budget -= 1;
        path.push(id);
        seen.insert(id);
        for child in plan
            .calls
            .iter()
            .filter(|s| s.site.caller == id)
            .map(|s| s.site.callee)
            .collect::<BTreeSet<_>>()
        {
            walk(child, plan, path, seen, budget)?;
        }
        path.pop();
        Ok(())
    }
    // Dead edges can make a stored source helper only statically reachable;
    // the higher source validator owns stored graph closure. Actual emitted
    // call edges must independently be acyclic even for unvisited helpers.
    let mut budget = 100_000;
    let mut seen = BTreeSet::new();
    for f in &plan.functions {
        walk(f.function, plan, &mut vec![], &mut seen, &mut budget)?;
    }
    for f in &plan.functions {
        let lo = BODY + f.start as u64;
        let hi = BODY + f.end as u64;
        let entry = c.prologue[&f.function];
        let n = slots(f, transport)?;
        let mut forbidden = BTreeSet::new();

        for (&pc, i) in c.instructions.range(entry..hi) {
            if i.mnemonic() == M::Ret {
                let a = pc.checked_sub(1).ok_or("O0 return underflow")?;
                let b = a.checked_sub(3).ok_or("O0 return underflow")?;
                if b < entry
                    || bytes_at(bytes, b, 5)? != [0x48, 0x89, 0xec, 0x5d, 0xc3]
                    || !c.instructions.contains_key(&a)
                    || !c.instructions.contains_key(&b)
                {
                    return err("O0 exact epilogue differs");
                }
                forbidden.insert(a);
                forbidden.insert(pc);
            }
        }
        for (&pc, i) in c.instructions.range(entry..hi) {
            let m = i.mnemonic();
            match m {
                M::Call if c.calls.contains_key(&pc) => {}
                M::Ret if forbidden.contains(&pc) => {}
                M::Pop if forbidden.contains(&pc) => {}
                M::Mov
                    if bytes_at(bytes, pc, i.len())? == [0x48, 0x89, 0xec]
                        && forbidden.contains(&i.next_ip()) => {}
                M::Mov if i.op0_kind() == K::Memory => {
                    if let Some(&(_, slot)) = c.outgoing.get(&pc) {
                        if store(i, f.frame_bytes / 8)? != (slot, R::RAX) {
                            return err("O0 exact outgoing store differs");
                        }
                    } else {
                        store(i, n)?;
                    }
                }
                M::Mov if i.op1_kind() == K::Memory => {
                    load(i, n)?;
                }
                M::Mov
                    if word_reg(i, 0).is_some()
                        && (word_reg(i, 1).is_some() || i.op1_kind() == K::Immediate64) => {}
                M::Add | M::Sub | M::Imul | M::And | M::Or | M::Xor | M::Cmp | M::Test
                    if i.op_count() == 2
                        && word_reg(i, 0).is_some()
                        && word_reg(i, 1).is_some() => {}
                M::Setb | M::Setae | M::Sete | M::Setne | M::Setbe | M::Seta
                    if i.op_count() == 1
                        && i.op0_kind() == K::Register
                        && matches!(i.op0_register(), R::AL | R::CL) => {}
                M::Movzx
                    if i.op_count() == 2
                        && matches!(
                            (i.op0_register(), i.op1_register()),
                            (R::RAX, R::AL) | (R::RCX, R::CL)
                        ) => {}
                M::Jl | M::Jge | M::Jle | M::Jg if wide => {
                    let target = Cpu::target(i)?;
                    if target < entry
                        || target >= hi
                        || !c.instructions.contains_key(&target)
                        || forbidden.contains(&target)
                        || c.transport_interior.contains(&target)
                    {
                        return err("wide call signed branch outside exact function");
                    }
                }
                M::Jmp | M::Jb | M::Jae | M::Je | M::Jne | M::Jbe | M::Ja => {
                    let target = Cpu::target(i)?;
                    if target < entry
                        || target >= hi
                        || !c.instructions.contains_key(&target)
                        || forbidden.contains(&target)
                        || c.transport_interior.contains(&target)
                    {
                        return err("O0 branch outside exact function body/boundary");
                    }
                }
                M::Ud2 => {}
                _ if wide && wide_word_instruction(i, bytes_at(bytes, pc, i.len())?) => {}
                _ => {
                    return Err(format!(
                        "O0 unsupported body instruction {:?} at {pc:#x}",
                        i.code()
                    ));
                }
            }
            if i.next_ip() == hi && !matches!(m, M::Ret | M::Jmp | M::Ud2) {
                return err("O0 fallthrough between functions");
            }
            if pc < lo {
                return err("O0 function geometry differs");
            }
        }
    }
    Ok(c)
}

fn saved(cpu: &Cpu<'_>) -> Result<[(u64, u64); 6], String> {
    let mut result = [(0, 0); 6];
    for (out, r) in result.iter_mut().zip(SAVED) {
        let raw = cpu.r[super::gpr(r)?.0];
        *out = (raw.known, raw.value & raw.known);
    }
    Ok(result)
}
fn snapshot(cpu: &Cpu<'_>, lo: u64, hi: u64) -> Result<Vec<Option<u8>>, String> {
    if !(STACK_LOW..=STACK_TOP).contains(&lo) || !(lo..=STACK_TOP).contains(&hi) || hi - lo > 32768
    {
        return err("O0 activation snapshot extent");
    }
    Ok((lo..hi).map(|p| cpu.stack.get(&p).copied()).collect())
}
struct Frame {
    f: usize,
    activation: usize,
    site: Option<O0CallSiteId>,
    entry_sp: u64,
    return_pc: u64,
    caller_sp: u64,
    saved: [(u64, u64); 6],
    caller_bytes: Vec<Option<u8>>,
    caller_hi: u64,
    init: BTreeSet<usize>,
    args: Vec<u64>,
}
fn frame_base(frame: &Frame) -> Result<u64, String> {
    frame
        .entry_sp
        .checked_sub(8)
        .ok_or("O0 frame underflow".into())
}
fn slot_address(frame: &Frame, index: usize) -> Result<u64, String> {
    frame_base(frame)?
        .checked_sub((index as u64 + 1) * 8)
        .ok_or("O0 slot underflow".into())
}
fn live_frame(cpu: &Cpu<'_>, frame: &Frame, f: &O0MachineFunction) -> Result<(), String> {
    let base = frame_base(frame)?;
    if cpu.reg(R::RBP)? != base
        || cpu.reg(R::RSP)?
            != base
                .checked_sub(f.frame_bytes as u64)
                .ok_or("O0 frame extent underflow")?
        || cpu.reg(R::RSP)? % 16 != 0
    {
        return err("O0 live frame RBP/RSP geometry differs");
    }
    Ok(())
}
struct Watch {
    events: Vec<O0CallEvent>,
    frames: Vec<Frame>,
    pending: Option<(usize, O0CallSiteId, u64)>,
    next: usize,
    max_depth: usize,
    max_stack: usize,
    root_return: Option<u64>,
}
impl Watch {
    fn emit(&mut self, event: O0CallEvent) -> Result<(), String> {
        if self.events.len() >= 12_288 {
            return err("O0 observed event bound (inconclusive)");
        }
        self.events.push(event);
        Ok(())
    }
    fn call(
        &mut self,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
        cat: &Catalog<'_>,
        site: Option<O0CallSiteId>,
        id: usize,
    ) -> Result<(), String> {
        if self.pending.is_some() || self.frames.len() >= 8 {
            return err("O0 call with pending destination or depth bound");
        }
        let callee = cat.functions[&id];
        let caller_sp = cpu.reg(R::RSP)?;
        if caller_sp % 16 != 0 {
            return err("O0 pre-CALL alignment differs");
        }
        let mut args = Vec::new();
        let caller_hi = if let Some(caller) = self.frames.last() {
            let f = cat.functions[&caller.f];
            live_frame(cpu, caller, f)?;
            if site.is_none_or(|s| s.caller != caller.f || s.callee != id) {
                return err("O0 dynamic site/active caller differs");
            }
            for (j, &local) in callee.parameters.iter().enumerate() {
                let slot = f.locals.len() + f.scratch_words + j;
                if !caller.init.contains(&slot) {
                    return err("O0 unstaged/uninitialized argument");
                }
                let v = if j < 6 {
                    cpu.reg(ARG[j])?
                } else {
                    let outbound = outgoing_slot(f, j, cat.transport)?;
                    let addr = slot_address(caller, outbound)?;
                    if !caller.init.contains(&outbound) || addr != caller_sp + ((j - 6) * 8) as u64
                    {
                        return err("O0 outgoing stack word uninitialized or wrong address");
                    }
                    cpu.mem(addr, 8)?
                };
                if !callee.locals[local].canonical(v)
                    || cpu.mem(slot_address(caller, slot)?, 8)? != v
                {
                    return err("O0 actual argument differs from ordered staging/word kind");
                }
                args.push(v);
            }
            caller.entry_sp + 8
        } else {
            if site.is_some()
                || !callee.parameters.is_empty()
                || cpu.ip != BASE
                || caller_sp != STACK_TOP
            {
                return err("O0 invalid root call");
            }
            STACK_TOP
        };
        let caller_bytes = snapshot(cpu, caller_sp, caller_hi)?;
        let parent = self.frames.last().map(|f| f.activation);
        let activation = self.next;
        self.next += 1;
        let state = saved(cpu)?;
        let entry_sp = caller_sp.checked_sub(8).ok_or("O0 call stack underflow")?;
        let return_pc = i.next_ip();
        if cpu.step(i)?.is_some()
            || cpu.ip != BODY + callee.start as u64
            || cpu.reg(R::RSP)? != entry_sp
            || entry_sp % 16 != 8
            || cpu.mem(entry_sp, 8)? != return_pc
        {
            return err("O0 actual direct CALL ABI/return address differs");
        }
        self.frames.push(Frame {
            f: id,
            activation,
            site,
            entry_sp,
            return_pc,
            caller_sp,
            saved: state,
            caller_bytes,
            caller_hi,
            init: BTreeSet::new(),
            args: if cat.transport.limit() > 6 {
                args.clone()
            } else {
                Vec::new()
            },
        });
        self.max_depth = self.max_depth.max(self.frames.len());
        self.emit(O0CallEvent::Enter {
            activation,
            parent,
            function: id,
            site,
            args,
        })
    }
    fn ret(&mut self, cpu: &mut Cpu<'_>, i: &Instruction, cat: &Catalog<'_>) -> Result<(), String> {
        if self.pending.is_some() {
            return err("O0 return with pending caller store");
        }
        let frame = self.frames.pop().ok_or("O0 RET without frame")?;
        let f = cat.functions[&frame.f];
        let value = cpu.reg(R::RAX)?;
        if !f.result.canonical(value)
            || cpu.reg(R::RSP)? != frame.entry_sp
            || cpu.mem(frame.entry_sp, 8)? != frame.return_pc
            || saved(cpu)? != frame.saved
        {
            return err("O0 result/return word/stack/preserved register differs");
        }
        if cpu.step(i)?.is_some()
            || cpu.ip != frame.return_pc
            || cpu.reg(R::RSP)? != frame.caller_sp
            || snapshot(cpu, frame.caller_sp, frame.caller_hi)? != frame.caller_bytes
        {
            return err("O0 return did not preserve caller frame");
        }
        self.emit(O0CallEvent::Return {
            activation: frame.activation,
            value,
        })?;
        if let Some(site) = frame.site {
            self.pending = Some((frame.activation, site, value));
        } else if self.frames.is_empty() && self.root_return.replace(value).is_none() {
        } else {
            return err("O0 root returned out of order");
        }
        Ok(())
    }
}

/// Opt-in actual decoded O0 call graph. The machine plan consists only of
/// proposed exact source/function/range/slot witnesses, never expected
/// values. Call arguments, return values and frame contents are observed from
/// the same actual CPU and compared independently by the source gate.
#[doc(hidden)]
pub fn model_closed_o0_calls_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &O0MachinePlan,
) -> Result<O0MachineObservation, String> {
    model_call_graph(bytes, fuel, plan, None, None, StackTransport::Register6)
}
#[doc(hidden)]
pub fn model_closed_o0_wide_calls_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &O0MachinePlan,
    wide: &[WideCallFunction],
) -> Result<O0MachineObservation, String> {
    model_call_graph(
        bytes,
        fuel,
        plan,
        Some(wide),
        None,
        StackTransport::Register6,
    )
}
/// Explicit ordinary closed-wide observer for up to 32 ordered words.
/// Unlike the selected-object observer, no sparse source ID set is accepted.
#[doc(hidden)]
pub fn model_closed_o0_stack32_calls_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &O0MachinePlan,
    wide: &[WideCallFunction],
) -> Result<O0MachineObservation, String> {
    model_call_graph(bytes, fuel, plan, Some(wide), None, StackTransport::Stack32)
}
/// Separate model for the exact selected original wide source closure.
/// This remains observation of supplied bytes, not source proof authority.
#[doc(hidden)]
pub fn model_selected_o0_wide_calls_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &O0MachinePlan,
    wide: &[WideCallFunction],
    original_ids: &[usize],
) -> Result<O0MachineObservation, String> {
    model_call_graph(
        bytes,
        fuel,
        plan,
        Some(wide),
        Some(original_ids),
        StackTransport::Register6,
    )
}
#[doc(hidden)]
pub fn model_selected_o0_stack8_calls_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &O0MachinePlan,
    wide: &[WideCallFunction],
    original_ids: &[usize],
) -> Result<O0MachineObservation, String> {
    model_call_graph(
        bytes,
        fuel,
        plan,
        Some(wide),
        Some(original_ids),
        StackTransport::Stack8,
    )
}
#[doc(hidden)]
pub fn model_selected_o0_stack32_calls_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &O0MachinePlan,
    wide: &[WideCallFunction],
    original_ids: &[usize],
) -> Result<O0MachineObservation, String> {
    model_call_graph(
        bytes,
        fuel,
        plan,
        Some(wide),
        Some(original_ids),
        StackTransport::Stack32,
    )
}
fn model_call_graph(
    bytes: &[u8],
    fuel: u64,
    plan: &O0MachinePlan,
    wide: Option<&[WideCallFunction]>,
    selected_ids: Option<&[usize]>,
    transport: StackTransport,
) -> Result<O0MachineObservation, String> {
    if fuel > 1_000_000 {
        return err("O0 call fuel bound (inconclusive)");
    }
    let image = Image::new(bytes, None)?;
    let cat = catalog(bytes, &image, plan, wide.is_some(), selected_ids, transport)?;
    if let Some(wide) = wide {
        wide_catalog(bytes, &cat, plan, wide)?;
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
    for r in SAVED {
        cpu.setreg(r, 0)?;
    }
    let mut w = Watch {
        events: vec![],
        frames: vec![],
        pending: None,
        next: 0,
        max_depth: 0,
        max_stack: 0,
        root_return: None,
    };
    for step in 0..fuel {
        let pc = cpu.ip;
        if w.frames.is_empty() {
            let i = cpu.image.instr(pc)?;
            if pc == BASE && w.next == 0 {
                w.call(&mut cpu, &i, &cat, None, plan.root)?;
            } else if matches!(pc, p if p==BASE+5 || p==BASE+8 || p==BASE+13)
                && w.root_return.is_some()
                && w.pending.is_none()
            {
                if let Some(exit) = cpu.step(&i)? {
                    if pc != BASE + 13
                        || Some(exit) != w.root_return
                        || cpu.reg(R::RSP)? != STACK_TOP
                    {
                        return err("O0 exact startup exit differs");
                    }
                    return Ok(O0MachineObservation {
                        elf: ElfObservation {
                            exit: exit as u8,
                            exit_arg: exit,
                            instructions: step + 1,
                        },
                        events: w.events,
                        max_depth: w.max_depth,
                        max_stack_bytes: w.max_stack,
                    });
                }
            } else {
                return err("O0 CPU left active function/startup sequence");
            }
        } else {
            let frame = w.frames.last_mut().unwrap();
            let f = cat.functions[&frame.f];
            if pc < BODY + f.start as u64 || pc >= BODY + f.end as u64 {
                return err("O0 active PC outside exact function");
            }
            let i = *cat
                .instructions
                .get(&pc)
                .ok_or("O0 active PC not decoded boundary")?;
            if let Some((activation, site, value)) = w.pending {
                if site.caller != frame.f
                    || store(&i, slots(f, transport)?)? != (site.destination, R::RAX)
                    || cpu.reg(R::RAX)? != value
                {
                    return err("O0 exact destination commit missing");
                }
                live_frame(&cpu, frame, f)?;
                let addr = slot_address(frame, site.destination)?;
                if cpu.addr(&i)? != addr || cpu.step(&i)?.is_some() || cpu.mem(addr, 8)? != value {
                    return err("O0 actual destination store differs");
                }
                frame.init.insert(site.destination);
                if wide.is_some() {
                    frame.init.retain(|&slot| slot < f.locals.len());
                }
                w.pending = None;
                w.emit(O0CallEvent::Destination {
                    activation,
                    site,
                    value,
                })?;
            } else if i.mnemonic() == M::Call {
                let site = *cat.calls.get(&pc).ok_or("O0 unbound actual call")?;
                w.call(&mut cpu, &i, &cat, Some(site), site.callee)?;
            } else if i.mnemonic() == M::Ret {
                w.ret(&mut cpu, &i, &cat)?;
            } else {
                let n = slots(f, transport)?;
                if let Some(&ordinal) = cat.ingress.get(&pc) {
                    live_frame(&cpu, frame, f)?;
                    let addr = frame_base(frame)? + 16 + ((ordinal - 6) * 8) as u64;
                    if cpu.addr(&i)? != addr
                        || addr != frame.caller_sp + ((ordinal - 6) * 8) as u64
                        || frame.args.get(ordinal).copied() != Some(cpu.mem(addr, 8)?)
                    {
                        return err("O0 actual fixed stack ingress differs");
                    }
                } else if let Some(&(ordinal, idx)) = cat.outgoing.get(&pc) {
                    live_frame(&cpu, frame, f)?;
                    let stage = f.locals.len() + f.scratch_words + ordinal;
                    if !frame.init.contains(&stage)
                        || cpu.addr(&i)? != slot_address(frame, idx)?
                        || cpu.addr(&i)? != cpu.reg(R::RSP)? + ((ordinal - 6) * 8) as u64
                        || cpu.mem(slot_address(frame, stage)?, 8)? != cpu.reg(R::RAX)?
                    {
                        return err("O0 actual outgoing staged word differs");
                    }
                    frame.init.insert(idx);
                } else if i.op0_kind() == K::Memory {
                    let (idx, reg) = store(&i, n)?;
                    live_frame(&cpu, frame, f)?;
                    if cpu.addr(&i)? != slot_address(frame, idx)?
                        || (idx < f.locals.len() && !f.locals[idx].canonical(cpu.reg(reg)?))
                    {
                        return err("O0 frame store address or canonical word differs");
                    }
                    if transport.limit() > 6 && pc < cat.prologue[&f.function] {
                        let j = f
                            .parameters
                            .iter()
                            .position(|&local| local == idx)
                            .ok_or("O0 pre-body store not formal home")?;
                        if frame.args.get(j).copied() != Some(cpu.reg(reg)?) {
                            return err("O0 actual formal home differs from ordered incoming word");
                        }
                    }
                    // The initial prologue is statically tied to each formal.
                    // Before body, every actual initialized local is its own home.
                    frame.init.insert(idx);
                } else if i.op1_kind() == K::Memory {
                    let (idx, _) = load(&i, n)?;
                    live_frame(&cpu, frame, f)?;
                    if !frame.init.contains(&idx) || cpu.addr(&i)? != slot_address(frame, idx)? {
                        return err("O0 fresh frame read uninitialized/wrong slot");
                    }
                }
                if cpu
                    .step(&i)
                    .map_err(|why| format!("O0 function {} at {pc:#x}: {why}", frame.f))?
                    .is_some()
                {
                    return err("O0 unexpected body exit");
                }
            }
        }
        let sp = cpu.reg(R::RSP)?;
        if !(STACK_LOW..=STACK_TOP).contains(&sp) || STACK_TOP - sp > 32768 {
            return err("O0 active modeled stack bound");
        }
        w.max_stack = w.max_stack.max((STACK_TOP - sp) as usize);
    }
    err("O0 call fuel exhausted (inconclusive)")
}
