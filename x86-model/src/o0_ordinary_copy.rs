//! Independent, bounded ordinary register Copy observation. The source adapter
//! supplies geometry and probe addresses, not expected machine words. Never
//! executes a host process. The selected callback observer remains unchanged.
use super::o0_calls::{O0WordKind, header};
use super::{Cpu, ElfObservation, Flags, Image, K, M, R, Reg, STACK_TOP, err};
use std::collections::{BTreeMap, BTreeSet};

const BODY: u64 = 0x400000 + 176 + 17;
const ARGS: [R; 6] = [R::RDI, R::RSI, R::RDX, R::RCX, R::R8, R::R9];
const SAVED: [R; 6] = [R::RBX, R::RBP, R::R12, R::R13, R::R14, R::R15];

#[derive(Clone, Debug)]
pub enum OrdinaryCopyResult {
    Scalar(O0WordKind),
    Hidden {
        pointer: i32,
        words: Vec<O0WordKind>,
    },
}
impl OrdinaryCopyResult {
    fn hidden(&self) -> bool {
        matches!(self, Self::Hidden { .. })
    }
}
#[derive(Clone, Debug)]
pub struct OrdinaryCopyFrame {
    pub id: usize,
    pub start: usize,
    pub end: usize,
    pub frame_bytes: usize,
    pub local_words: usize,
    pub params: Vec<(i32, O0WordKind)>,
    pub result: OrdinaryCopyResult,
    pub ingress_end: usize,
    pub blocks: Vec<usize>,
    pub local_writes: BTreeMap<usize, i32>,
    pub hidden_stores: BTreeMap<usize, usize>,
    pub returns: BTreeSet<usize>, // epilogue beginnings
}
#[derive(Clone, Debug)]
pub struct OrdinaryCopySite {
    pub ordinal: usize,
    pub caller: usize,
    pub callee: usize,
    pub offset: usize,
    pub stage: Vec<i32>, // exact ordered wire banks, pointer first if hidden
    pub hidden_base: Option<i32>,
    pub destinations: Vec<i32>,
    pub commit_end: usize,
}
#[derive(Clone, Debug)]
pub struct OrdinaryCopyProbe {
    pub activation: usize,
    pub function: usize,
    pub offset: usize,
    pub slots: Vec<i32>,
    pub rax: bool,
}
#[derive(Clone, Debug)]
pub struct OrdinaryCopyPlan {
    pub root: usize,
    pub frames: Vec<OrdinaryCopyFrame>,
    pub sites: Vec<OrdinaryCopySite>,
    pub probes: Vec<OrdinaryCopyProbe>,
}
#[derive(Debug, Eq, PartialEq)]
pub enum OrdinaryCopyEvent {
    Enter {
        id: usize,
        function: usize,
        words: Vec<u64>,
    },
    Block {
        id: usize,
        block: usize,
    },
    Call {
        id: usize,
        ordinal: usize,
        child: usize,
        words: Vec<u64>,
    },
    HiddenStore {
        id: usize,
        lane: usize,
        word: u64,
    },
    Return {
        id: usize,
        words: Vec<u64>,
        rax: u64,
    },
    Destination {
        id: usize,
        ordinal: usize,
        words: Vec<u64>,
    },
    Probe {
        ordinal: usize,
        words: Vec<u64>,
        rax: Option<u64>,
    },
}
#[derive(Debug, Eq, PartialEq)]
pub struct OrdinaryCopyObservation {
    pub elf: ElfObservation,
    pub events: Vec<OrdinaryCopyEvent>,
    pub depth: usize,
}
fn bad<T>(s: &str) -> Result<T, String> {
    err(&format!("ordinary Copy: {s}"))
}
fn slot(frame: &OrdinaryCopyFrame, rbp: u64, d: i32) -> Result<u64, String> {
    if d >= 0
        || !d.unsigned_abs().is_multiple_of(8)
        || d.unsigned_abs() as usize > frame.frame_bytes
    {
        return bad("slot outside exact frame");
    }
    rbp.checked_add_signed(i64::from(d))
        .ok_or_else(|| "ordinary slot overflow".into())
}
fn snapshot(c: &Cpu<'_>, lo: u64) -> Result<Vec<Option<u8>>, String> {
    if lo > STACK_TOP || STACK_TOP - lo > 32768 {
        return bad("caller snapshot bound");
    }
    Ok((lo..STACK_TOP).map(|p| c.stack.get(&p).copied()).collect())
}
fn saved(c: &Cpu<'_>) -> Result<Vec<u64>, String> {
    SAVED.iter().map(|&r| c.reg(r)).collect()
}
fn frame_offset(c: &Cpu<'_>, f: &OrdinaryCopyFrame) -> Result<usize, String> {
    c.ip.checked_sub(BODY + f.start as u64)
        .and_then(|o| usize::try_from(o).ok())
        .filter(|&o| o < f.end - f.start)
        .ok_or_else(|| "ordinary PC outside activation".into())
}
fn reg_packet(c: &Cpu<'_>, f: &OrdinaryCopyFrame) -> Result<Vec<u64>, String> {
    let first = usize::from(f.result.hidden());
    f.params
        .iter()
        .enumerate()
        .map(|(i, (_, kind))| {
            let w = c.reg(ARGS[first + i])?;
            if !kind.canonical(w) {
                return bad("noncanonical actual argument");
            }
            Ok(w)
        })
        .collect()
}
fn word(c: &Cpu<'_>, f: &OrdinaryCopyFrame, a: &Activation, d: i32) -> Result<u64, String> {
    if !a.init.contains(&d) {
        return bad("read from uninitialized current activation");
    }
    c.mem(slot(f, a.rbp, d)?, 8)
}
struct Activation {
    id: usize,
    function: usize,
    rbp: u64,
    caller_sp: u64,
    return_pc: u64,
    saved: Vec<u64>,
    caller: Vec<Option<u8>>,
    hidden: Option<u64>,
    written: Vec<u64>,
    init: BTreeSet<i32>,
    packet: Vec<u64>,
    entered: bool,
    site: Option<usize>,
    pending: Option<(usize, Vec<u64>)>,
}
fn activation(
    c: &Cpu<'_>,
    id: usize,
    function: usize,
    next_ip: u64,
    site: Option<usize>,
    hidden: Option<u64>,
    packet: Vec<u64>,
) -> Result<Activation, String> {
    let sp = c.reg(R::RSP)?;
    if sp % 16 != 0 || sp < STACK_TOP - 32768 + 16 {
        return bad("CALL stack alignment/bound");
    }
    Ok(Activation {
        id,
        function,
        rbp: sp - 16,
        caller_sp: sp,
        return_pc: next_ip,
        saved: saved(c)?,
        caller: snapshot(c, sp)?,
        hidden,
        written: vec![],
        init: BTreeSet::new(),
        packet,
        entered: false,
        site,
        pending: None,
    })
}
fn push_event(events: &mut Vec<OrdinaryCopyEvent>, event: OrdinaryCopyEvent) -> Result<(), String> {
    if events.len() >= 32768 {
        return bad("event bound");
    }
    events.push(event);
    Ok(())
}
fn branch(m: M) -> bool {
    matches!(
        m,
        M::Jmp | M::Je | M::Jne | M::Ja | M::Jae | M::Jb | M::Jbe | M::Jl | M::Jle | M::Jg | M::Jge
    )
}
fn scalar(m: M) -> bool {
    matches!(
        m,
        M::Mov
            | M::Lea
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
    )
}
/// Evidence only for the finite register subset, no native or publication authority.
#[doc(hidden)]
pub fn model_ordinary_register_copy_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &OrdinaryCopyPlan,
) -> Result<OrdinaryCopyObservation, String> {
    header(bytes)?;
    if fuel > 100_000
        || plan.frames.len() > 64
        || plan.frames.is_empty()
        || plan.sites.len() > 4096
        || plan.probes.len() > 16384
    {
        return bad("plan bound");
    }
    let image = Image::new(bytes, None)?;
    let mut frames = BTreeMap::new();
    let mut boundaries = BTreeMap::new();
    let mut extent = 0;
    for f in &plan.frames {
        if f.start != extent
            || f.end <= f.start
            || f.end > bytes.len() - 193
            || f.frame_bytes > 2048
            || !f.frame_bytes.is_multiple_of(16)
            || f.local_words > f.frame_bytes / 8
            || f.params.len() + usize::from(f.result.hidden()) > 6
            || frames.insert(f.id, f).is_some()
        {
            return bad("frame partition");
        }
        extent = f.end;
        let mut pc = f.start;
        let mut insns = BTreeSet::new();
        while pc < f.end {
            let ins = image.instr(BODY + pc as u64)?;
            insns.insert(pc - f.start);
            pc = pc
                .checked_add(ins.len())
                .ok_or("ordinary instruction extent")?;
        }
        if pc != f.end
            || !insns.contains(&f.ingress_end)
            || f.blocks.is_empty()
            || f.blocks.windows(2).any(|p| p[0] >= p[1])
            || f.blocks
                .iter()
                .any(|b| !insns.contains(b) || *b < f.ingress_end)
            || f.returns.is_empty()
            || f.returns.iter().any(|&p| {
                !insns.contains(&p)
                    || bytes.get(193 + f.start + p..193 + f.start + p + 5)
                        != Some(&[0x48, 0x89, 0xec, 0x5d, 0xc3])
            })
        {
            return bad("frame instruction boundaries/epilogue");
        }
        let prologue = if f.frame_bytes == 0 { 4 } else { 11 };
        if bytes.get(193 + f.start..193 + f.start + 4) != Some(&[0x55, 0x48, 0x89, 0xe5])
            || f.frame_bytes != 0
                && (bytes.get(193 + f.start + 4..193 + f.start + 7) != Some(&[0x48, 0x81, 0xec])
                    || bytes.get(193 + f.start + 7..193 + f.start + 11)
                        != Some(&(f.frame_bytes as u32).to_le_bytes()))
            || f.ingress_end != prologue + 7 * (f.params.len() + usize::from(f.result.hidden()))
        {
            return bad("frame prologue/ingress geometry");
        }
        let mut formal_slots = BTreeSet::new();
        for &(d, _) in &f.params {
            slot(f, STACK_TOP, d)?;
            if d.unsigned_abs() as usize > f.local_words * 8 || !formal_slots.insert(d) {
                return bad("formal slots");
            }
        }
        if let OrdinaryCopyResult::Hidden { pointer, words } = &f.result {
            slot(f, STACK_TOP, *pointer)?;
            if pointer.unsigned_abs() as usize <= f.local_words * 8 || words.len() > 32 {
                return bad("hidden frame");
            }
        }
        // Decode exact ordered ingress stores independently, even when two
        // physical words happen to be equal in this concrete source run.
        let mut ingress: Vec<i32> = match &f.result {
            OrdinaryCopyResult::Scalar(_) => vec![],
            OrdinaryCopyResult::Hidden { pointer, .. } => vec![*pointer],
        };
        ingress.extend(f.params.iter().map(|(d, _)| *d));
        for (i, &d) in ingress.iter().enumerate() {
            let at = prologue + 7 * i;
            let ins = image.instr(BODY + (f.start + at) as u64)?;
            if !insns.contains(&at)
                || ins.mnemonic() != M::Mov
                || ins.len() != 7
                || ins.op0_kind() != K::Memory
                || ins.op1_register() != ARGS[i]
                || ins.memory_base() != R::RBP
                || ins.memory_index() != R::None
                || ins.memory_displacement64() as i64 != i64::from(d)
                || Cpu::width(&ins, 0)? != 8
                || (d.unsigned_abs() as usize <= f.local_words * 8
                    && f.local_writes.get(&at) != Some(&d))
            {
                return bad("actual ordered formal ingress");
            }
        }
        for (&p, &d) in &f.local_writes {
            slot(f, STACK_TOP, d)?;
            if !insns.contains(&p) || d.unsigned_abs() as usize > f.local_words * 8 {
                return bad("source write catalog");
            }
        }
        for (&p, &lane) in &f.hidden_stores {
            if !insns.contains(&p)
                || !matches!(&f.result,OrdinaryCopyResult::Hidden{words,..} if lane<words.len())
            {
                return bad("hidden write catalog");
            }
        }
        boundaries.insert(f.id, insns);
    }
    if extent != bytes.len() - 193
        || plan.frames[0].id != plan.root
        || frames[&plan.root].result.hidden()
        || !frames[&plan.root].params.is_empty()
    {
        return bad("root/whole image partition");
    }
    let mut sites = BTreeMap::new();
    let mut ordinals = BTreeMap::new();
    for s in &plan.sites {
        let f = *frames.get(&s.caller).ok_or("ordinary caller missing")?;
        let g = *frames.get(&s.callee).ok_or("ordinary callee missing")?;
        let h = match &g.result {
            OrdinaryCopyResult::Scalar(_) => 1,
            OrdinaryCopyResult::Hidden { words, .. } => words.len(),
        };
        if s.callee == plan.root
            || !boundaries[&s.caller].contains(&s.offset)
            || !boundaries[&s.caller].contains(&s.commit_end)
            || s.commit_end < s.offset + 5
            || s.stage.len() != g.params.len() + usize::from(g.result.hidden())
            || s.destinations.len() != h
            || s.hidden_base.is_some() != g.result.hidden()
            || sites.insert((s.caller, s.offset), s).is_some()
            || ordinals.insert(s.ordinal, s).is_some()
        {
            return bad("call site geometry");
        }
        let ins = image.instr(BODY + (f.start + s.offset) as u64)?;
        if ins.mnemonic() != M::Call
            || ins.len() != 5
            || Cpu::target(&ins)? != BODY + g.start as u64
        {
            return bad("actual direct call target");
        }
        let base = s
            .offset
            .checked_sub(7 * s.stage.len())
            .ok_or("ordinary wire extent")?;
        let mut wire_bank = BTreeSet::new();
        for (i, &d) in s.stage.iter().enumerate() {
            slot(f, STACK_TOP, d)?;
            let p = base + 7 * i;
            if d.unsigned_abs() as usize <= f.local_words * 8
                || !wire_bank.insert(d)
                || !boundaries[&f.id].contains(&p)
            {
                return bad("staged bank geometry");
            }
            // Decode each actual full-word wire load, independent of emitter's byte metadata.
            let ixs = image.instr(BODY + (f.start + p) as u64)?;
            if ixs.mnemonic() != M::Mov
                || ixs.len() != 7
                || ixs.op0_register() != ARGS[i]
                || ixs.op1_kind() != K::Memory
                || ixs.memory_base() != R::RBP
                || ixs.memory_index() != R::None
                || ixs.memory_displacement64() as i64 != i64::from(d)
                || Cpu::width(&ixs, 1)? != 8
            {
                return bad("actual ordered wire load");
            }
        }
        for &d in &s.destinations {
            slot(f, STACK_TOP, d)?;
            if d.unsigned_abs() as usize > f.local_words * 8 {
                return bad("destination local geometry");
            }
        }
        if let Some(b) = s.hidden_base {
            for j in 0..h.max(1) {
                let d = b
                    .checked_add(8 * j as i32)
                    .ok_or("ordinary hidden extent")?;
                slot(f, STACK_TOP, d)?;
                if d.unsigned_abs() as usize <= f.local_words * 8 || wire_bank.contains(&d) {
                    return bad("hidden buffer aliases local/wire");
                }
            }
        }
    }
    for p in &plan.probes {
        let f = *frames.get(&p.function).ok_or("ordinary probe frame")?;
        if !boundaries[&p.function].contains(&p.offset) || p.slots.len() > 256 {
            return bad("probe boundary");
        }
        for &d in &p.slots {
            slot(f, STACK_TOP, d)?;
        }
    }
    let mut c = Cpu {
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
    c.setreg(R::RSP, STACK_TOP)?;
    for r in SAVED {
        c.setreg(r, 0)?;
    }
    let root = activation(&c, 0, plan.root, c.ip + 5, None, None, vec![])?;
    let first = c.image.instr(c.ip)?;
    if c.step(&first)?.is_some()
        || c.ip != BODY
        || c.reg(R::RSP)? != STACK_TOP - 8
        || c.mem(STACK_TOP - 8, 8)? != root.return_pc
    {
        return bad("root actual CALL");
    }
    let mut stack = vec![root];
    let mut next = 1;
    let mut depth = 1;
    let mut cursor = 0;
    let mut events = vec![];
    for step in 1..fuel {
        let current_depth = stack.len();
        let Some(a) = stack.last_mut() else {
            return bad("root lost");
        };
        let f = frames[&a.function];
        let off = frame_offset(&c, f)?;
        let ins = c.image.instr(c.ip)?;
        if !boundaries[&f.id].contains(&off) {
            return bad("non-instruction execution");
        }
        let full_sp = a.rbp - f.frame_bytes as u64;
        let ret_pop = f.returns.iter().any(|p| *p + 3 == off);
        let ret_op = f.returns.iter().any(|p| *p + 4 == off);
        let ingress_setup = f.frame_bytes != 0 && off == 4;
        if off == 0 {
            if c.reg(R::RSP)? != a.caller_sp - 8 || c.reg(R::RBP)? != a.saved[1] {
                return bad("entry stack");
            }
        } else if off == 1 {
            if c.reg(R::RSP)? != a.rbp || c.reg(R::RBP)? != a.saved[1] {
                return bad("saved frame pointer");
            }
        } else if ingress_setup || ret_pop {
            if c.reg(R::RSP)? != a.rbp || c.reg(R::RBP)? != a.rbp {
                return bad("frame adjustment geometry");
            }
        } else if ret_op {
            if c.reg(R::RSP)? != a.caller_sp - 8 || saved(&c)? != a.saved {
                return bad("preserved register/return stack");
            }
        } else if c.reg(R::RSP)? != full_sp || c.reg(R::RBP)? != a.rbp {
            return bad("active frame geometry");
        }
        if off == f.ingress_end {
            if a.entered {
                return bad("repeated ingress");
            }
            let actual = f
                .params
                .iter()
                .map(|&(d, k)| {
                    let w = word(&c, f, a, d)?;
                    if !k.canonical(w) {
                        return bad("noncanonical actual ingress");
                    }
                    Ok(w)
                })
                .collect::<Result<Vec<_>, String>>()?;
            if actual != a.packet {
                return bad("actual ingress differs from registers");
            }
            if let OrdinaryCopyResult::Hidden { pointer, .. } = &f.result
                && Some(word(&c, f, a, *pointer)?) != a.hidden
            {
                return bad("actual hidden ingress differs");
            }
            a.entered = true;
            push_event(
                &mut events,
                OrdinaryCopyEvent::Enter {
                    id: a.id,
                    function: f.id,
                    words: actual,
                },
            )?;
        }
        if let Some((ordinal, expected)) = &a.pending {
            let s = ordinals[ordinal];
            if off == s.commit_end {
                let words = s
                    .destinations
                    .iter()
                    .map(|&d| word(&c, f, a, d))
                    .collect::<Result<Vec<_>, _>>()?;
                if &words != expected {
                    return bad("actual destination differs from returned packet");
                }
                push_event(
                    &mut events,
                    OrdinaryCopyEvent::Destination {
                        id: a.id,
                        ordinal: *ordinal,
                        words,
                    },
                )?;
                a.pending = None;
            }
        }
        if let Some(block) = f.blocks.iter().position(|&b| b == off) {
            push_event(&mut events, OrdinaryCopyEvent::Block { id: a.id, block })?;
        }
        while let Some(p) = plan.probes.get(cursor) {
            if (p.activation, p.function, p.offset) != (a.id, f.id, off) {
                break;
            }
            let words = p
                .slots
                .iter()
                .map(|&d| word(&c, f, a, d))
                .collect::<Result<Vec<_>, _>>()?;
            let rax = p.rax.then(|| c.reg(R::RAX)).transpose()?;
            push_event(
                &mut events,
                OrdinaryCopyEvent::Probe {
                    ordinal: cursor,
                    words,
                    rax,
                },
            )?;
            cursor += 1;
        }
        if ins.mnemonic() == M::Call {
            let s = *sites.get(&(f.id, off)).ok_or("ordinary unexpected CALL")?;
            let g = frames[&s.callee];
            if !a.entered || a.pending.is_some() || current_depth >= 8 || c.reg(R::RSP)? != full_sp
            {
                return bad("call depth/phase");
            }
            let packet = reg_packet(&c, g)?;
            let hidden = s.hidden_base.map(|d| slot(f, a.rbp, d)).transpose()?;
            if hidden.is_some() && Some(c.reg(R::RDI)?) != hidden {
                return bad("actual hidden address");
            }
            let wire = hidden.into_iter().chain(packet.iter().copied());
            for (&d, w) in s.stage.iter().zip(wire) {
                if word(&c, f, a, d)? != w {
                    return bad("actual staged packet differs");
                }
            }
            let child = activation(
                &c,
                next,
                g.id,
                ins.next_ip(),
                Some(s.ordinal),
                hidden,
                packet.clone(),
            )?;
            push_event(
                &mut events,
                OrdinaryCopyEvent::Call {
                    id: a.id,
                    ordinal: s.ordinal,
                    child: next,
                    words: packet,
                },
            )?;
            next += 1;
            if c.step(&ins)?.is_some()
                || c.ip != BODY + g.start as u64
                || c.reg(R::RSP)? != child.caller_sp - 8
                || c.mem(child.caller_sp - 8, 8)? != child.return_pc
            {
                return bad("actual call transfer");
            }
            stack.push(child);
            depth = depth.max(stack.len());
            continue;
        }
        if ins.mnemonic() == M::Ret {
            if !ret_op
                || !a.entered
                || a.pending.is_some()
                || c.mem(a.caller_sp - 8, 8)? != a.return_pc
            {
                return bad("actual RET phase/address");
            }
            let rax = c.reg(R::RAX)?;
            let words = match &f.result {
                OrdinaryCopyResult::Scalar(k) if k.canonical(rax) && a.written.is_empty() => {
                    vec![rax]
                }
                OrdinaryCopyResult::Hidden { words, .. }
                    if rax == 0 && words.len() == a.written.len() =>
                {
                    a.written.clone()
                }
                _ => return bad("actual scalar/hidden return"),
            };
            let mut caller = a.caller.clone();
            if let Some(h) = a.hidden {
                for j in 0..a.written.len() * 8 {
                    let p = h + j as u64;
                    let k = p
                        .checked_sub(a.caller_sp)
                        .and_then(|n| usize::try_from(n).ok())
                        .ok_or("ordinary hidden caller offset")?;
                    *caller.get_mut(k).ok_or("ordinary hidden caller extent")? =
                        c.stack.get(&p).copied();
                }
            }
            if c.step(&ins)?.is_some()
                || c.ip != a.return_pc
                || c.reg(R::RSP)? != a.caller_sp
                || snapshot(&c, a.caller_sp)? != caller
            {
                return bad("actual caller preservation");
            }
            let id = a.id;
            let source_site = a.site;
            push_event(
                &mut events,
                OrdinaryCopyEvent::Return {
                    id,
                    words: words.clone(),
                    rax,
                },
            )?;
            stack.pop();
            if let Some(parent) = stack.last_mut() {
                let s = ordinals[&source_site.ok_or("ordinary child site absent")?];
                if s.caller != parent.function || parent.pending.is_some() {
                    return bad("caller restoration identity");
                }
                if let Some(b) = s.hidden_base {
                    for j in 0..words.len() {
                        parent.init.insert(b + 8 * j as i32);
                    }
                }
                parent.pending = Some((s.ordinal, words));
                continue;
            }
            if id != 0
                || source_site.is_some()
                || cursor != plan.probes.len()
                || c.ip != 0x400000 + 176 + 5
            {
                return bad("root completed chronology");
            }
            // Exact remaining startup bytes were checked independently by header().
            for n in 1..=3 {
                let i = c.image.instr(c.ip)?;
                if let Some(exit) = c.step(&i)? {
                    if n != 3 || exit != rax || c.reg(R::RSP)? != STACK_TOP || step + 1 + n > fuel {
                        return bad("root actual full exit");
                    }
                    return Ok(OrdinaryCopyObservation {
                        elf: ElfObservation {
                            exit: exit as u8,
                            exit_arg: exit,
                            instructions: step + 1 + n,
                        },
                        events,
                        depth,
                    });
                }
            }
            return bad("root exit absent");
        }
        if let Some(&lane) = f.hidden_stores.get(&off) {
            let OrdinaryCopyResult::Hidden { words, .. } = &f.result else {
                return bad("hidden write on scalar");
            };
            let h = a.hidden.ok_or("ordinary hidden pointer missing")?;
            let w = c.reg(R::RAX)?;
            if lane != a.written.len()
                || !words[lane].canonical(w)
                || ins.mnemonic() != M::Mov
                || ins.op0_kind() != K::Memory
                || ins.op1_register() != R::RAX
                || ins.memory_base() != R::RDX
                || ins.memory_index() != R::None
                || Cpu::width(&ins, 0)? != 8
                || c.addr(&ins)? != h + 8 * lane as u64
            {
                return bad("actual hidden lane store");
            }
            if c.step(&ins)?.is_some() || c.mem(h + 8 * lane as u64, 8)? != w {
                return bad("actual hidden store bytes");
            }
            a.written.push(w);
            push_event(
                &mut events,
                OrdinaryCopyEvent::HiddenStore {
                    id: a.id,
                    lane,
                    word: w,
                },
            )?;
            continue;
        }
        // Only exact stack operations from prologue/epilogue; preserve all
        // callee-save registers and forbid transient foreign-frame stores.
        if off == 0 || off == 1 || ingress_setup || ret_pop || f.returns.contains(&off) {
            if c.step(&ins)?.is_some() {
                return bad("frame early exit");
            }
            continue;
        }
        if !scalar(ins.mnemonic()) && !branch(ins.mnemonic()) {
            return bad("opcode outside ordinary subset");
        }
        if branch(ins.mnemonic()) {
            let t = Cpu::target(&ins)?
                .checked_sub(BODY + f.start as u64)
                .and_then(|x| usize::try_from(x).ok())
                .ok_or("ordinary branch target")?;
            if !boundaries[&f.id].contains(&t) || t < f.ingress_end {
                return bad("branch target boundary");
            }
        }
        let memory = ins.op0_kind() == K::Memory || ins.op1_kind() == K::Memory;
        let mut write = None;
        if memory {
            let addr = c.addr(&ins)?;
            if ins.memory_base() != R::RBP
                || ins.memory_index() != R::None
                || addr < full_sp
                || addr.checked_add(8).is_none_or(|e| e > a.rbp)
                || addr % 8 != 0
            {
                return bad("foreign-frame memory access");
            }
            let d = i32::try_from(addr as i128 - a.rbp as i128)
                .map_err(|_| "ordinary slot displacement")?;
            if ins.mnemonic() != M::Lea {
                if ins.mnemonic() != M::Mov
                    || Cpu::width(&ins, if ins.op0_kind() == K::Memory { 0 } else { 1 })? != 8
                {
                    return bad("ordinary memory operation shape");
                }
                if ins.op0_kind() == K::Memory {
                    if ins.op1_kind() != K::Register
                        || (d.unsigned_abs() as usize <= f.local_words * 8
                            && f.local_writes.get(&off) != Some(&d))
                    {
                        return bad("unexpected original local write");
                    }
                    write = Some(d);
                } else if !a.init.contains(&d) {
                    return bad("uninitialized actual local read");
                }
            }
        }
        if f.local_writes.get(&off).is_some_and(|d| write != Some(*d)) {
            return bad("missing actual source local store");
        }
        let saved_before = saved(&c)?;
        if c.step(&ins)?.is_some() || saved(&c)? != saved_before || c.reg(R::RSP)? != full_sp {
            return bad("ordinary instruction altered frame/preserved registers");
        }
        if let Some(d) = write {
            a.init.insert(d);
        }
    }
    bad("ordinary model fuel exhausted")
}
