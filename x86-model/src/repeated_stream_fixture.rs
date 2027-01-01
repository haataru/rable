//! Model-only observer for the compiler-owned bounded repeated line fixture.
//! No new decoded instruction, host operation, mapping or public executable
//! admission. All addresses below originate in fixed linked definitions and
//! the actual modeled caller frame, never in an external address parameter.
use super::closed_stream_fixture::{
    ResultSlot, fixed_fixture_symbols, reg_one, regs, save_register, stack_adjust, stack_word,
};
use super::{
    CallWatch, Cpu, ElfObservation, Instruction, K, M, R, ReportWriteObservation, ReportWriteReply,
    Stdin, byte_memory, byte_stdio, err, line_stdio::terminal_kind, model_observed,
};

const MAX_LINES: usize = 32;
const MAX_READS: usize = 544;
const MAX_WRITES: usize = 512;
const CALLEE_SAVES: [R; 5] = [R::RBX, R::R12, R::R13, R::R14, R::R15];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamFixtureScalar {
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    Bool,
}
impl StreamFixtureScalar {
    pub(super) fn canonical(self, v: u64) -> bool {
        match self {
            Self::I8 => v == v as i8 as i64 as u64,
            Self::I16 => v == v as i16 as i64 as u64,
            Self::I32 => v == v as i32 as i64 as u64,
            Self::I64 | Self::U64 => true,
            Self::U8 => v <= u64::from(u8::MAX),
            Self::U16 => v <= u64::from(u16::MAX),
            Self::U32 => v <= u64::from(u32::MAX),
            Self::Bool => v <= 1,
        }
    }
}

/// Private caller's relative compiled frame descriptor, supplied by the
/// closed compiler test and bound there to exactly the linked object bytes.
/// No supplied pointer, symbol or arbitrary memory extent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RepeatedStreamFixtureFrame {
    pub state_types: Vec<StreamFixtureScalar>,
    pub frame_size: u32,
    pub slot_offset: u32,
    pub slot_size: u32,
    pub init_site: u32,
    pub step_site: u32,
    pub read_sites: [u32; 17],
    pub write_sites: [u32; 16],
}
impl RepeatedStreamFixtureFrame {
    fn n(&self) -> usize {
        self.state_types.len()
    }
    fn outgoing(&self) -> u64 {
        ((self.n() + 5).saturating_sub(6) * 8).next_multiple_of(16) as u64
    }
    fn allocation(&self) -> u64 {
        u64::from(self.frame_size) + self.outgoing()
    }
    fn valid(&self, main_size: u64) -> Result<(), String> {
        if !(1..=8).contains(&self.n())
            || self.slot_size as usize != (2 * self.n() + 5) * 8
            || !self.slot_offset.is_multiple_of(8)
            || !self.frame_size.is_multiple_of(16)
            || self.frame_size > 4096
            || u64::from(self.slot_offset) + u64::from(self.slot_size) > u64::from(self.frame_size)
        {
            return err("unsupported repeated fixture frame/schema");
        }
        let mut sites = self
            .read_sites
            .iter()
            .chain(&self.write_sites)
            .copied()
            .chain([self.init_site, self.step_site])
            .collect::<Vec<_>>();
        sites.sort_unstable();
        if sites.iter().any(|&s| u64::from(s) + 5 > main_size)
            || sites
                .windows(2)
                .any(|p| u64::from(p[0]) + 5 > u64::from(p[1]))
        {
            return err("repeated fixture call sites overlap or exceed main");
        }
        Ok(())
    }
    fn canonical(&self, words: &[u64]) -> bool {
        words.len() == self.n()
            && words
                .iter()
                .zip(&self.state_types)
                .all(|(&v, &t)| t.canonical(v))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum RepeatedStreamStop {
    EmptyEof = 0,
    PartialEof = 1,
    Overflow = 2,
    ReadError = 3,
    ApplicationStop = 4,
    LineLimit = 5,
    WriteFailure = 6,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RepeatedStreamLineObservation {
    pub input: [u64; 4],
    pub read_start: usize,
    pub read_end: usize,
    pub consumed: usize,
    pub state: Option<Vec<u64>>,
    pub result: Option<Vec<u64>>,
    pub write_start: usize,
    pub write_end: usize,
    pub committed: bool,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RepeatedStreamFixtureObservation {
    pub elf: ElfObservation,
    pub initial: Vec<u64>,
    pub lines: Vec<RepeatedStreamLineObservation>,
    /// Actual initialized committed region observed before frame deallocation.
    pub final_state: Vec<u64>,
    pub stop: RepeatedStreamStop,
    pub reads: Vec<Stdin>,
    pub writes: Vec<ReportWriteObservation>,
    pub unused_reads: usize,
    pub unused_writes: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Init,
    Reading,
    Step,
    Writing,
    Commit,
    Stopped(RepeatedStreamStop),
}
struct Frame {
    entry_sp: u64,
    return_ip: u64,
    original_rbp: u64,
    saved_values: [u64; 5],
    rbp: u64,
    base: u64,
    slot: u64,
    prologue: usize,
    next_ip: u64,
    saves: Vec<(usize, u64)>,
    body: bool,
    closing: usize,
    returned: bool,
}
#[derive(Debug)]
enum Kind {
    Init,
    Step { state: Vec<u64>, input: [u64; 4] },
    Read { prior: usize },
    Write { prior: usize, byte: u8 },
}
struct Pending {
    kind: Kind,
    return_ip: u64,
    entry_sp: u64,
    syscall: bool,
}

pub(super) struct RepeatedWatch {
    pub(super) init_entry: u64,
    pub(super) step_entry: u64,
    pub(super) main_entry: u64,
    pub(super) read_entry: u64,
    pub(super) write_entry: u64,
    main_end: u64,
    read_end: u64,
    write_end: u64,
    descriptor: RepeatedStreamFixtureFrame,
    frame: Option<Frame>,
    pending: Option<Pending>,
    phase: Phase,
    initial: Option<Vec<u64>>,
    state: Vec<u64>,
    final_state: Option<Vec<u64>>,
    lines: Vec<RepeatedStreamLineObservation>,
    read_start: usize,
    read_sites: Vec<u32>,
    write_sites: Vec<u32>,
}

fn reads<'a>(cpu: &'a Cpu<'_>) -> Result<&'a [Stdin], String> {
    Ok(&cpu
        .stream
        .as_ref()
        .ok_or("missing repeated read environment")?
        .reads)
}
fn writes<'a>(cpu: &'a Cpu<'_>) -> Result<&'a [ReportWriteObservation], String> {
    Ok(&cpu
        .stream
        .as_ref()
        .and_then(|s| s.report.as_ref())
        .ok_or("missing repeated write environment")?
        .events)
}
fn slot_words(result: &[u64], n: usize) -> Result<([u8; 16], usize), String> {
    let Some(&[lo, hi, used, status, stop]) = result.get(n..) else {
        return err("invalid repeated proposal shape");
    };
    if used > 16 || status > 255 || stop > 1 {
        return err("noncanonical repeated report fields");
    }
    let mut bytes = [0; 16];
    bytes[..8].copy_from_slice(&lo.to_le_bytes());
    bytes[8..].copy_from_slice(&hi.to_le_bytes());
    Ok((bytes, used as usize))
}
fn completed_input(replies: &[Stdin]) -> Result<Option<[u64; 4]>, String> {
    let Some(kind) = terminal_kind(replies) else {
        return if replies.len() < 17 {
            Ok(None)
        } else {
            err("repeated read exceeded line capacity")
        };
    };
    let mut bytes = [0; 16];
    for (dst, reply) in bytes.iter_mut().zip(&replies[..replies.len() - 1]) {
        let Stdin::Byte(b) = reply else {
            return err("invalid completed line prefix");
        };
        *dst = *b;
    }
    Ok(Some([
        u64::from_le_bytes(bytes[..8].try_into().unwrap()),
        u64::from_le_bytes(bytes[8..].try_into().unwrap()),
        (replies.len() - 1) as u64,
        kind,
    ]))
}

impl RepeatedWatch {
    fn new(
        ranges: [(u64, u64); 5],
        descriptor: RepeatedStreamFixtureFrame,
    ) -> Result<Self, String> {
        let [
            (init_entry, _),
            (step_entry, _),
            (main_entry, main_end),
            (read_entry, read_end),
            (write_entry, write_end),
        ] = ranges;
        descriptor.valid(
            main_end
                .checked_sub(main_entry)
                .ok_or("invalid repeated main extent")?,
        )?;
        Ok(Self {
            init_entry,
            step_entry,
            main_entry,
            main_end,
            read_entry,
            read_end,
            write_entry,
            write_end,
            descriptor,
            frame: None,
            pending: None,
            phase: Phase::Init,
            initial: None,
            state: Vec::new(),
            final_state: None,
            lines: Vec::new(),
            read_start: 0,
            read_sites: Vec::new(),
            write_sites: Vec::new(),
        })
    }
    fn in_main(&self, ip: u64) -> bool {
        (self.main_entry..self.main_end).contains(&ip)
    }
    fn in_read(&self, ip: u64) -> bool {
        (self.read_entry..self.read_end).contains(&ip)
    }
    fn in_write(&self, ip: u64) -> bool {
        (self.write_entry..self.write_end).contains(&ip)
    }
    fn actual_save(&self, i: &Instruction) -> Option<(usize, u64)> {
        if i.op0_kind() != K::Memory {
            return None;
        }
        let offset = i.memory_displacement64();
        CALLEE_SAVES
            .iter()
            .position(|&reg| save_register(i, reg, offset))
            .map(|idx| (idx, offset))
    }
    fn enter_main(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if self.frame.is_some()
            || i.mnemonic() != M::Call
            || i.ip() != cpu.image.entry
            || i.op0_kind() != K::NearBranch64
            || i.near_branch64() != self.main_entry
        {
            return err("repeated main was not directly entered once");
        }
        let entry_sp = cpu.reg(R::RSP)?;
        if entry_sp.checked_add(8) != Some(super::STACK_TOP)
            || stack_word(cpu, entry_sp)? != i.next_ip()
        {
            return err("repeated main entry return differs");
        }
        let rbp = entry_sp.checked_sub(8).ok_or("repeated rbp underflow")?;
        let base = rbp
            .checked_sub(self.descriptor.allocation())
            .ok_or("repeated frame underflow")?;
        Cpu::stack_range(base, 8)?;
        let slot = base
            .checked_add(self.descriptor.outgoing() + u64::from(self.descriptor.slot_offset))
            .ok_or("repeated slot overflow")?;
        let mut saved_values = [0; 5];
        for (dst, reg) in saved_values.iter_mut().zip(CALLEE_SAVES) {
            *dst = cpu.reg(reg)?;
        }
        self.frame = Some(Frame {
            entry_sp,
            return_ip: i.next_ip(),
            original_rbp: cpu.reg(R::RBP)?,
            saved_values,
            rbp,
            base,
            slot,
            prologue: 0,
            next_ip: self.main_entry,
            saves: Vec::new(),
            body: false,
            closing: 0,
            returned: false,
        });
        Ok(())
    }
    fn before_main(&self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        let f = self
            .frame
            .as_ref()
            .ok_or("repeated main instruction without frame")?;
        if f.returned || self.pending.is_some() {
            return err("repeated main outside active caller frame");
        }
        if f.prologue < 3 {
            let good = match f.prologue {
                0 => reg_one(i, M::Push, R::RBP),
                1 => regs(i, M::Mov, R::RBP, R::RSP),
                _ => stack_adjust(i, M::Sub, self.descriptor.allocation()),
            };
            if !good || i.ip() != f.next_ip {
                return err("unsupported repeated main prologue");
            }
            return Ok(());
        }
        if f.closing != 0 {
            let good = match f.closing {
                1 => regs(i, M::Mov, R::RSP, R::RBP),
                2 => reg_one(i, M::Pop, R::RBP),
                3 => i.mnemonic() == M::Ret && i.op_count() == 0,
                _ => false,
            };
            if !good || i.ip() != f.next_ip {
                return err("unsupported repeated main epilogue");
            }
            return Ok(());
        }
        if cpu.reg(R::RSP)? != f.base || cpu.reg(R::RBP)? != f.rbp {
            return err("repeated main frame changed");
        }
        if !f.body
            && let Some((idx, offset)) = self.actual_save(i)
        {
            let end = offset
                .checked_add(8)
                .ok_or("repeated callee save overflow")?;
            let allocation = self.descriptor.allocation();
            let slot_start = f.slot - f.base;
            let slot_end = slot_start + u64::from(self.descriptor.slot_size);
            if i.ip() != f.next_ip
                || !offset.is_multiple_of(8)
                || offset < allocation.saturating_sub(48)
                || end > allocation
                || (offset < slot_end && slot_start < end)
                || f.saves.iter().any(|&(r, o)| r == idx || o == offset)
            {
                return err("unsupported or overlapping repeated callee-save cell");
            }
            return Ok(());
        }
        if i.mnemonic() == M::Call {
            let site =
                u32::try_from(i.ip() - self.main_entry).map_err(|_| "repeated site overflow")?;
            if i.op0_kind() != K::NearBranch64 || i.next_ip() != i.ip() + 5 {
                return err("repeated main call is not fixed direct call");
            }
            let target = i.near_branch64();
            let good = if target == self.init_entry {
                self.phase == Phase::Init && site == self.descriptor.init_site
            } else if target == self.step_entry {
                self.phase == Phase::Step && site == self.descriptor.step_site
            } else if target == self.read_entry {
                self.phase == Phase::Reading
                    && self.descriptor.read_sites.contains(&site)
                    && !self.read_sites.contains(&site)
                    && self.read_sites.len() < 17
            } else if target == self.write_entry {
                self.phase == Phase::Writing
                    && self.descriptor.write_sites.contains(&site)
                    && !self.write_sites.contains(&site)
                    && self.write_sites.len() < 16
            } else {
                false
            };
            if !good {
                return err("repeated main call site or protocol phase differs");
            }
        } else if i.mnemonic() == M::Add
            && i.op0_kind() == K::Register
            && i.op0_register() == R::RSP
        {
            if !matches!(self.phase, Phase::Stopped(_))
                || !stack_adjust(i, M::Add, self.descriptor.allocation())
                || self.final_state.is_some()
            {
                return err("repeated frame deallocated before terminal state");
            }
            let snapshot = cpu
                .repeated_state_slot
                .as_ref()
                .ok_or("missing repeated state slot")?
                .snapshot(cpu)?;
            if snapshot != self.state {
                return err("actual committed region differs at exit");
            }
        } else if i.mnemonic() == M::Ret {
            return err("repeated main returned before restoration");
        }
        Ok(())
    }
    fn after_main(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        let save = self.actual_save(i);
        let f = self.frame.as_mut().ok_or("missing repeated frame")?;
        if f.prologue < 3 {
            let good = match f.prologue {
                0 => cpu.reg(R::RSP)? == f.rbp && stack_word(cpu, f.rbp)? == f.original_rbp,
                1 => cpu.reg(R::RBP)? == f.rbp && cpu.reg(R::RSP)? == f.rbp,
                _ => cpu.reg(R::RSP)? == f.base && cpu.reg(R::RBP)? == f.rbp,
            };
            if !good || cpu.ip != i.next_ip() {
                return err("actual repeated prologue differs");
            }
            f.prologue += 1;
            f.next_ip = i.next_ip();
            return Ok(());
        }
        if !f.body {
            if let Some((idx, offset)) = save {
                if cpu.ip != i.next_ip() || stack_word(cpu, f.base + offset)? != f.saved_values[idx]
                {
                    return err("actual repeated callee save differs");
                }
                f.saves.push((idx, offset));
                f.next_ip = i.next_ip();
                return Ok(());
            }
            // Fixed slot metadata must not overlap any actually saved register;
            // prior checks enforce this before the first body instruction.
            f.body = true;
        }
        if f.closing == 0 && stack_adjust(i, M::Add, self.descriptor.allocation()) {
            if cpu.reg(R::RSP)? != f.rbp || cpu.reg(R::RBP)? != f.rbp {
                return err("actual repeated deallocation differs");
            }
            self.final_state = Some(
                cpu.repeated_state_slot
                    .as_ref()
                    .ok_or("missing repeated state slot")?
                    .snapshot(cpu)?,
            );
            f.closing = 1;
            f.next_ip = i.next_ip();
            return Ok(());
        }
        if f.closing != 0 {
            let stop = match self.phase {
                Phase::Stopped(s) => s,
                _ => return err("repeated epilogue without terminal phase"),
            };
            let good = match f.closing {
                1 => {
                    cpu.reg(R::RSP)? == f.rbp && cpu.reg(R::RBP)? == f.rbp && cpu.ip == i.next_ip()
                }
                2 => {
                    cpu.reg(R::RSP)? == f.entry_sp
                        && cpu.reg(R::RBP)? == f.original_rbp
                        && cpu.ip == i.next_ip()
                }
                3 => {
                    cpu.reg(R::RSP)? == f.entry_sp + 8
                        && cpu.reg(R::RBP)? == f.original_rbp
                        && cpu.ip == f.return_ip
                        && cpu.reg(R::RAX)? == stop as u64
                        && CALLEE_SAVES
                            .into_iter()
                            .zip(f.saved_values)
                            .all(|(r, v)| cpu.reg(r).is_ok_and(|w| w == v))
                }
                _ => false,
            };
            if !good {
                return err("actual repeated main restoration/stop code differs");
            }
            if f.closing == 3 {
                f.returned = true;
            } else {
                f.closing += 1;
                f.next_ip = i.next_ip();
            }
        }
        Ok(())
    }

    pub(super) fn before(&self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if self.in_main(i.ip()) {
            self.before_main(cpu, i)?;
        }
        if i.mnemonic() != M::Syscall {
            return Ok(());
        }
        let number = cpu.reg(R::RAX)?;
        if number == 60 {
            if !self.frame.as_ref().is_some_and(|f| f.returned)
                || self.pending.is_some()
                || !matches!(self.phase, Phase::Stopped(_))
            {
                return err("repeated fixture exit before completed terminal return");
            }
            return Ok(());
        }
        let p = self
            .pending
            .as_ref()
            .ok_or("repeated syscall outside fixed runtime call")?;
        let f = self
            .frame
            .as_ref()
            .ok_or("missing repeated frame at syscall")?;
        if p.syscall || cpu.reg(R::RSP)? != p.entry_sp || p.entry_sp >= f.base {
            return err("unexpected repeated runtime scratch frame");
        }
        match p.kind {
            Kind::Read { .. } if number == 0 && self.in_read(i.ip()) => Ok(()),
            Kind::Write { byte, .. } if number == 1 && self.in_write(i.ip()) => {
                let a = cpu.reg(R::RSI)?;
                if cpu.stack.get(&a).copied() != Some(byte) {
                    return err("actual repeated stdout scratch differs from active report byte");
                }
                Ok(())
            }
            _ => err("repeated syscall outside fixed modeled one-byte runtime"),
        }
    }
    fn start_call(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
        let frame = self
            .frame
            .as_ref()
            .ok_or("repeated call without observed frame")?;
        if self.pending.is_some()
            || !frame.body
            || frame.closing != 0
            || frame.returned
            || i.mnemonic() != M::Call
            || !self.in_main(i.ip())
            || cpu.reg(R::RSP)?.checked_add(8) != Some(frame.base)
            || cpu.reg(R::RBP)? != frame.rbp
        {
            return err("repeated helper call outside exact caller frame");
        }
        let site = u32::try_from(i.ip() - self.main_entry).map_err(|_| "repeated site overflow")?;
        let n = self.descriptor.n();
        let target = cpu.ip;
        let kind = if target == self.init_entry {
            if self.phase != Phase::Init
                || site != self.descriptor.init_site
                || cpu.reg(R::RDI)? != frame.slot
            {
                return err("repeated initializer slot/site mismatch");
            }
            cpu.fixture_result = Some(ResultSlot::new_repeated(
                frame.slot,
                n,
                frame.base + self.descriptor.outgoing(),
            )?);
            Kind::Init
        } else if target == self.step_entry {
            if self.phase != Phase::Step
                || site != self.descriptor.step_site
                || cpu.reg(R::RDI)? != frame.slot + (n * 8) as u64
            {
                return err("repeated proposal slot/site mismatch");
            }
            let line = self.lines.last().ok_or("missing completed line")?;
            let mut args = Vec::with_capacity(n + 4);
            for reg in [R::RSI, R::RDX, R::RCX, R::R8, R::R9]
                .into_iter()
                .take(n + 4)
            {
                args.push(cpu.reg(reg)?);
            }
            for idx in 5..n + 4 {
                args.push(stack_word(cpu, frame.base + ((idx - 5) * 8) as u64)?);
            }
            let state = args[..n].to_vec();
            let input: [u64; 4] = args[n..]
                .try_into()
                .map_err(|_| "repeated argument shape")?;
            let observed = cpu
                .repeated_state_slot
                .as_ref()
                .ok_or("missing committed repeated slot")?
                .snapshot(cpu)?;
            if state != self.state
                || state != observed
                || !self.descriptor.canonical(&state)
                || input != line.input
            {
                return err(
                    "repeated step state/input words differ from actual committed state and input",
                );
            }
            cpu.fixture_result = Some(ResultSlot::new_repeated(
                frame.slot + (n * 8) as u64,
                n + 5,
                frame.base + self.descriptor.outgoing(),
            )?);
            Kind::Step { state, input }
        } else if target == self.read_entry {
            if self.phase != Phase::Reading
                || self.lines.len() >= MAX_LINES
                || self.read_sites.contains(&site)
                || !self.descriptor.read_sites.contains(&site)
                || self.read_sites.len() >= 17
                || reads(cpu)?.len() >= MAX_READS
            {
                return err("repeated read beyond fixed line/profile bounds");
            }
            self.read_sites.push(site);
            Kind::Read {
                prior: reads(cpu)?.len(),
            }
        } else if target == self.write_entry {
            if self.phase != Phase::Writing
                || self.write_sites.contains(&site)
                || !self.descriptor.write_sites.contains(&site)
                || writes(cpu)?.len() >= MAX_WRITES
            {
                return err("repeated write outside active bounded report");
            }
            let line = self.lines.last().ok_or("missing report line")?;
            let (bytes, used) = slot_words(line.result.as_ref().ok_or("missing proposal")?, n)?;
            let index = writes(cpu)?.len() - line.write_start;
            if index >= used || cpu.reg(R::RDI)? != u64::from(bytes[index]) {
                return err("repeated write argument differs from active report prefix");
            }
            self.write_sites.push(site);
            Kind::Write {
                prior: writes(cpu)?.len(),
                byte: bytes[index],
            }
        } else {
            return err("unknown repeated call target");
        };
        self.pending = Some(Pending {
            kind,
            return_ip: i.next_ip(),
            entry_sp: cpu.reg(R::RSP)?,
            syscall: false,
        });
        Ok(())
    }
    fn finish_call(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
        let p = self.pending.take().ok_or("missing repeated call")?;
        let frame = self.frame.as_ref().ok_or("missing repeated caller frame")?;
        if i.mnemonic() != M::Ret
            || cpu.reg(R::RSP)? != p.entry_sp + 8
            || cpu.reg(R::RBP)? != frame.rbp
        {
            return err("repeated helper did not return to exact caller");
        }
        let raw = cpu.reg(R::RAX)?;
        let n = self.descriptor.n();
        match p.kind {
            Kind::Init => {
                if p.syscall || raw != 0 {
                    return err("invalid repeated initializer return");
                }
                let slot = cpu
                    .fixture_result
                    .take()
                    .ok_or("missing repeated initializer result slot")?;
                let state = slot.fresh_words(cpu)?;
                if !self.descriptor.canonical(&state) {
                    return err("noncanonical repeated initial state");
                }
                self.initial = Some(state.clone());
                self.state = state;
                self.phase = Phase::Reading;
                cpu.repeated_state_slot = Some(ResultSlot::new_repeated(
                    frame.slot,
                    n,
                    frame.base + self.descriptor.outgoing(),
                )?);
            }
            Kind::Step { state, input } => {
                if p.syscall || raw != 0 {
                    return err("invalid repeated transition return");
                }
                let result = cpu
                    .fixture_result
                    .take()
                    .ok_or("missing repeated proposal slot")?
                    .fresh_words(cpu)?;
                if !self.descriptor.canonical(&result[..n]) {
                    return err("noncanonical repeated next state");
                }
                let (_, used) = slot_words(&result, n)?;
                let line = self
                    .lines
                    .last_mut()
                    .ok_or("missing completed repeated line")?;
                if line.input != input || line.result.is_some() {
                    return err("repeated proposal identity differs");
                }
                line.state = Some(state);
                line.result = Some(result);
                self.phase = if used == 0 {
                    Phase::Commit
                } else {
                    Phase::Writing
                };
            }
            Kind::Read { prior } => {
                let all = reads(cpu)?;
                if !p.syscall || all.len() != prior + 1 {
                    return err("repeated read call did not complete exactly one modeled response");
                }
                let expected = match all[prior] {
                    Stdin::Byte(v) => u64::from(v),
                    Stdin::Eof => 256,
                    Stdin::Error => 257,
                };
                if raw != expected {
                    return err("repeated read runtime returned wrong response code");
                }
                let line_reads = &all[self.read_start..];
                if let Some(input) = completed_input(line_reads)? {
                    let write_start = writes(cpu)?.len();
                    let consumed = line_reads
                        .iter()
                        .filter(|r| matches!(r, Stdin::Byte(_)))
                        .count();
                    self.lines.push(RepeatedStreamLineObservation {
                        input,
                        read_start: self.read_start,
                        read_end: all.len(),
                        consumed,
                        state: None,
                        result: None,
                        write_start,
                        write_end: write_start,
                        committed: false,
                    });
                    self.phase = if input[3] == 2 {
                        Phase::Stopped(RepeatedStreamStop::EmptyEof)
                    } else {
                        Phase::Step
                    };
                }
            }
            Kind::Write { prior, byte } => {
                let all = writes(cpu)?;
                if !p.syscall || all.len() != prior + 1 || all[prior].byte != byte {
                    return err("repeated write did not complete exact modeled byte");
                }
                let expected = if all[prior].reply == ReportWriteReply::Success {
                    0
                } else {
                    u64::MAX
                };
                if raw != expected {
                    return err("repeated write runtime returned wrong status");
                }
                let line = self.lines.last_mut().ok_or("missing active report")?;
                line.write_end = all.len();
                let (_, used) = slot_words(line.result.as_ref().ok_or("missing proposal")?, n)?;
                if all[prior].reply != ReportWriteReply::Success {
                    self.phase = Phase::Stopped(RepeatedStreamStop::WriteFailure);
                } else if line.write_end - line.write_start == used {
                    self.phase = Phase::Commit;
                }
            }
        }
        Ok(())
    }
    fn commit(&mut self, cpu: &mut Cpu<'_>) -> Result<(), String> {
        let Some(slot) = cpu.repeated_state_slot.as_ref() else {
            return Ok(());
        };
        if self.phase != Phase::Commit {
            if slot.dirty() {
                return err(
                    "actual committed state changed before complete output or after terminal stop",
                );
            }
            return Ok(());
        }
        if !slot.fresh() {
            return Ok(());
        }
        let actual = slot.fresh_words(cpu)?;
        let n = self.descriptor.n();
        let lines = self.lines.len();
        let line = self.lines.last_mut().ok_or("missing committed line")?;
        let result = line.result.as_ref().ok_or("missing committed proposal")?;
        if actual != result[..n] || !self.descriptor.canonical(&actual) {
            return err("committed repeated state differs from actual proposal");
        }
        self.state = actual;
        line.committed = true;
        cpu.repeated_state_slot
            .as_mut()
            .expect("observed state slot")
            .reset();
        self.phase = match line.input[3] {
            1 => Phase::Stopped(RepeatedStreamStop::PartialEof),
            3 => Phase::Stopped(RepeatedStreamStop::Overflow),
            4 => Phase::Stopped(RepeatedStreamStop::ReadError),
            0 if result[n + 4] == 1 => Phase::Stopped(RepeatedStreamStop::ApplicationStop),
            0 if lines == MAX_LINES => Phase::Stopped(RepeatedStreamStop::LineLimit),
            0 => Phase::Reading,
            _ => return err("invalid committed terminal kind"),
        };
        self.read_start = line.read_end;
        self.read_sites.clear();
        self.write_sites.clear();
        Ok(())
    }
    pub(super) fn entered(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if cpu.ip == self.main_entry {
            self.enter_main(cpu, i)?;
        }
        if self.in_main(i.ip()) {
            self.after_main(cpu, i)?;
        }
        if i.mnemonic() == M::Syscall {
            let p = self
                .pending
                .as_mut()
                .ok_or("repeated syscall without runtime call")?;
            p.syscall = true;
        }
        if self.pending.as_ref().is_some_and(|p| cpu.ip == p.return_ip) {
            self.finish_call(cpu, i)?;
        }
        if [
            self.init_entry,
            self.step_entry,
            self.read_entry,
            self.write_entry,
        ]
        .contains(&cpu.ip)
        {
            self.start_call(cpu, i)?;
        }
        self.commit(cpu)
    }
}

/// Source expectation for one unanswered request, never a successful exit.
/// Only the separately bound 1..8-state single-CPU observer may compare it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnStreamCutpoint {
    pub line_index: usize,
    pub committed_lines: usize,
    pub line_read_start: usize,
    pub line_write_start: usize,
    pub state: Vec<u64>,
    pub reads: Vec<Stdin>,
    pub delivered: Vec<u8>,
    /// None means an unanswered read. Some is the full uncommitted ABI
    /// return (next state + report/status/stop) and the next attempted byte.
    pub pending_output: Option<(Vec<u64>, u8)>,
}

/// Separate same-CPU conditional Copy adjunct for the bounded 1..8-state Stream13
/// route. The existing outer watch retains all argument, report, completion,
/// committed-state, and syscall policy. This adapter cannot expand that
/// policy or grant arbitrary callback address/stack access.
pub(super) struct OwnStreamWatch<'p> {
    outer: RepeatedWatch,
    inner: super::own_fold_copy::Watch<'p>,
    cutpoint: Option<&'p OwnStreamCutpoint>,
    matched: bool,
}
impl<'p> OwnStreamWatch<'p> {
    fn new(
        ranges: [(u64, u64); 5],
        descriptor: RepeatedStreamFixtureFrame,
        plan: &'p super::OwnFoldCopyPlan,
        stack: &'p super::StackedCopyPlan,
        fuel: u64,
    ) -> Result<Self, String> {
        use super::{FoldCopyNamespace, FoldCopyRoot, own_fold_copy::RootBinding};
        let outer = RepeatedWatch::new(ranges, descriptor)?;
        let n = outer.descriptor.n();
        let step_words = n + 5;
        // The independently validated caller descriptor fixes the exact
        // width; the same linked root definition must expose its distinct
        // hidden result width and complete argument wire inventory.
        if !(1..=8).contains(&n)
            || plan
                .frames
                .iter()
                .any(|f| f.id.namespace != FoldCopyNamespace::Stream)
            || !(1..=MAX_LINES + 1).contains(&plan.activities.len())
            || plan.activities[0].root != FoldCopyRoot::Init
            || plan.activities[1..]
                .iter()
                .any(|a| a.root != FoldCopyRoot::Step)
        {
            return err("own repeated Stream13 original scope/activities differ");
        }
        let root_frame = |observer, range: (u64, u64), wire, hidden| {
            let mut list = plan.frames.iter().filter(|f| f.id.observer == observer);
            list.next().is_some_and(|f| {
                (f.start, f.end) == range && f.wire_words == wire && f.hidden_words == Some(hidden)
            }) && list.next().is_none()
        };
        if !root_frame(0, ranges[0], 1, n) || !root_frame(1, ranges[1], step_words, step_words) {
            return err("own repeated exact original root extent/ABI differs");
        }
        let bindings = [
            RootBinding {
                root: FoldCopyRoot::Init,
                site: Some(
                    outer
                        .main_entry
                        .checked_add(u64::from(outer.descriptor.init_site))
                        .ok_or("own Stream init site overflow")?,
                ),
                target: ranges[0],
            },
            RootBinding {
                root: FoldCopyRoot::Step,
                site: Some(
                    outer
                        .main_entry
                        .checked_add(u64::from(outer.descriptor.step_site))
                        .ok_or("own Stream step site overflow")?,
                ),
                target: ranges[1],
            },
        ];
        let inner = super::own_fold_copy::Watch::new_stacked(plan, stack, &bindings, fuel, 13)?;
        Ok(Self {
            outer,
            inner,
            cutpoint: None,
            matched: false,
        })
    }
    pub(super) fn entry(&self) -> u64 {
        self.outer.init_entry
    }
    pub(super) fn validate_entries(&self, image: &super::Image<'_>) -> Result<(), String> {
        for entry in [
            self.outer.main_entry,
            self.outer.init_entry,
            self.outer.step_entry,
            self.outer.read_entry,
            self.outer.write_entry,
        ] {
            image.instr(entry)?;
            if entry == image.entry {
                return err("own repeated fixture helper cannot be the process entry");
            }
        }
        self.inner.validate(image)
    }
    fn root_before(&self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if !self.outer.in_main(i.ip()) || i.mnemonic() != M::Call {
            return Ok(());
        }
        let off = u32::try_from(i.ip() - self.outer.main_entry)
            .map_err(|_| "own repeated root offset")?;
        let is_init = off == self.outer.descriptor.init_site;
        let is_step = off == self.outer.descriptor.step_site;
        let target = Cpu::target(i)?;
        if !(is_init
            || is_step
            || target == self.outer.init_entry
            || target == self.outer.step_entry)
        {
            return Ok(());
        }
        let frame = self
            .outer
            .frame
            .as_ref()
            .ok_or("own repeated root without observed caller frame")?;
        let (phase, slot, entry) = if is_init {
            (Phase::Init, frame.slot, self.outer.init_entry)
        } else if is_step {
            (
                Phase::Step,
                frame
                    .slot
                    .checked_add(8 * self.outer.descriptor.n() as u64)
                    .ok_or("own repeated proposal extent")?,
                self.outer.step_entry,
            )
        } else {
            return err("own repeated root target outside exact source call site");
        };
        if target != entry
            || cpu.reg(R::RDI)? != slot
            || cpu.reg(R::RSP)? != frame.base
            || cpu.reg(R::RBP)? != frame.rbp
            || !frame.body
            || frame.returned
            || frame.closing != 0
            || self.outer.pending.is_some()
            || self.outer.phase != phase
        {
            return err("own repeated actual root call/result bank differs");
        }
        Ok(())
    }
    pub(super) fn before(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        self.outer.before(cpu, i)?;
        self.root_before(cpu, i)?;
        self.inner.before(cpu, i)?;
        if let Some(expected) = self.cutpoint
            && i.mnemonic() == M::Syscall
            && cpu.reg(R::RAX)? <= 1
            && reads(cpu)?.len() == expected.reads.len()
            && writes(cpu)?.len() == expected.delivered.len()
        {
            if self.matched {
                return err("duplicate own stream suspension cutpoint");
            }
            self.compare_cutpoint(cpu, expected)?;
            self.matched = true;
        }
        Ok(())
    }

    fn compare_cutpoint(&self, cpu: &Cpu<'_>, expected: &OwnStreamCutpoint) -> Result<(), String> {
        let w = &self.outer;
        let f = w
            .frame
            .as_ref()
            .ok_or("missing repeated frame at cutpoint")?;
        let p = w
            .pending
            .as_ref()
            .ok_or("missing repeated request at cutpoint")?;
        let slot = cpu
            .repeated_state_slot
            .as_ref()
            .ok_or("missing committed state slot at cutpoint")?;
        let actual_state = slot.snapshot(cpu)?;
        if slot.dirty()
            || actual_state != w.state
            || actual_state != expected.state
            || reads(cpu)? != expected.reads.as_slice()
            || writes(cpu)?
                .iter()
                .zip(&expected.delivered)
                .any(|(a, b)| a.reply != ReportWriteReply::Success || a.byte != *b)
            || w.lines.iter().filter(|l| l.committed).count() != expected.committed_lines
            || w.read_start != expected.line_read_start
        {
            return err("own stream suspended committed state or delivered prefix differs");
        }
        match (&p.kind, &expected.pending_output) {
            (Kind::Read { prior }, None)
                if w.phase == Phase::Reading
                    && *prior == expected.reads.len()
                    && w.lines.len() == expected.line_index
                    && expected.line_write_start == expected.delivered.len() =>
            {
                Ok(())
            }
            (Kind::Write { prior, byte }, Some((proposal, attempted)))
                if w.phase == Phase::Writing
                    && *prior == expected.delivered.len()
                    && byte == attempted
                    && w.lines.len().checked_sub(1) == Some(expected.line_index) =>
            {
                let line = w
                    .lines
                    .last()
                    .ok_or("missing repeated proposal at cutpoint")?;
                let n = w.descriptor.n();
                if line.committed
                    || line.write_start != expected.line_write_start
                    || line.result.as_ref() != Some(proposal)
                    || proposal.len() != n + 5
                {
                    return err("own stream suspended uncommitted proposal differs");
                }
                // Observe the actual live spill bank too, not only the
                // watch's earlier return snapshot or equal output bytes.
                for (i, word) in proposal.iter().enumerate() {
                    if stack_word(cpu, f.slot + ((n + i) * 8) as u64)? != *word {
                        return err("own stream suspended proposal bank differs");
                    }
                }
                Ok(())
            }
            _ => err("own stream suspended line, phase or next attempted byte differs"),
        }
    }
    pub(super) fn accesses(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        // Observe actual post-instruction bytes before outer consumes the
        // live result slot at root RET. No duplicate CPU execution.
        self.inner.after(cpu, i)
    }
    pub(super) fn entered(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
        self.outer.entered(cpu, i)
    }
    pub(super) fn finish(&self) -> Result<super::FoldCopyStats, String> {
        self.inner.finish()
    }
    fn exhaustion(&self, progress: &byte_stdio::ScheduleProgress) -> Result<(), String> {
        // A missing abstract runtime reply is not a successful machine exit.
        // But it may retain the original typed diagnostic only once every
        // source activity that preceded it has completed exactly.
        self.inner.finish()?;
        let p = self
            .outer
            .pending
            .as_ref()
            .ok_or("own repeated exhaustion without actual runtime call")?;
        let good = match progress.exhaustion() {
            Some((byte_stdio::ScheduleEnd::Read, completed_reads, _)) => {
                matches!(p.kind,Kind::Read{prior} if prior==completed_reads)
                    && self.outer.phase == Phase::Reading
            }
            Some((byte_stdio::ScheduleEnd::Write, _, completed_writes)) => {
                matches!(p.kind,Kind::Write{prior,..} if prior==completed_writes)
                    && self.outer.phase == Phase::Writing
            }
            None => false,
        };
        if !good || p.syscall {
            return err("own repeated missing response outside exact original runtime phase");
        }
        if let Some(expected) = self.cutpoint {
            let end = if expected.pending_output.is_some() {
                byte_stdio::ScheduleEnd::Write
            } else {
                byte_stdio::ScheduleEnd::Read
            };
            if !self.matched
                || progress.exhaustion()
                    != Some((end, expected.reads.len(), expected.delivered.len()))
            {
                return err("own stream missing response not at checked original cutpoint");
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnRepeatedStreamObservation {
    pub stream: RepeatedStreamFixtureObservation,
    pub closure: super::FoldCopyStats,
}

/// Typed failure from the fixed repeated stream decoder. Exhaustion is not a
/// successful machine completion, and neither kind is inferred from error
/// text. Counts describe only actually completed modeled requests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RepeatedStreamModelError {
    ReadScheduleExhausted {
        completed_reads: usize,
        completed_writes: usize,
        diagnostic: String,
    },
    WriteScheduleExhausted {
        completed_reads: usize,
        completed_writes: usize,
        diagnostic: String,
    },
    Rejected(String),
}
impl RepeatedStreamModelError {
    pub fn into_diagnostic(self) -> String {
        match self {
            Self::ReadScheduleExhausted { diagnostic, .. }
            | Self::WriteScheduleExhausted { diagnostic, .. }
            | Self::Rejected(diagnostic) => diagnostic,
        }
    }

    fn classify(diagnostic: String, progress: &byte_stdio::ScheduleProgress) -> Self {
        match progress.exhaustion() {
            Some((byte_stdio::ScheduleEnd::Read, completed_reads, completed_writes)) => {
                Self::ReadScheduleExhausted {
                    completed_reads,
                    completed_writes,
                    diagnostic,
                }
            }
            Some((byte_stdio::ScheduleEnd::Write, completed_reads, completed_writes)) => {
                Self::WriteScheduleExhausted {
                    completed_reads,
                    completed_writes,
                    diagnostic,
                }
            }
            None => Self::Rejected(diagnostic),
        }
    }
}
impl std::fmt::Display for RepeatedStreamModelError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let diagnostic = match self {
            Self::ReadScheduleExhausted { diagnostic, .. }
            | Self::WriteScheduleExhausted { diagnostic, .. }
            | Self::Rejected(diagnostic) => diagnostic,
        };
        f.write_str(diagnostic)
    }
}
impl std::error::Error for RepeatedStreamModelError {}

/// The same bounded observer, with a separate typed diagnostic for an actual
/// missing read/write response. All other failures remain rejection. No new
/// response, invented EOF, partial execution value, instruction or syscall
/// is admitted by this API.
pub fn model_repeated_stream_fixture_elf_checked(
    bytes: &[u8],
    fuel: u64,
    frame: RepeatedStreamFixtureFrame,
    reads: &[Stdin],
    writes: &[ReportWriteReply],
) -> Result<RepeatedStreamFixtureObservation, RepeatedStreamModelError> {
    let progress = byte_stdio::ScheduleProgress::default();
    model_repeated_stream_fixture_inner(bytes, fuel, frame, reads, writes, &progress)
        .map_err(|why| RepeatedStreamModelError::classify(why, &progress))
}

/// Compatibility wrapper retaining the original diagnostic strings.
pub fn model_repeated_stream_fixture_elf(
    bytes: &[u8],
    fuel: u64,
    frame: RepeatedStreamFixtureFrame,
    reads: &[Stdin],
    writes: &[ReportWriteReply],
) -> Result<RepeatedStreamFixtureObservation, String> {
    model_repeated_stream_fixture_elf_checked(bytes, fuel, frame, reads, writes)
        .map_err(RepeatedStreamModelError::into_diagnostic)
}

/// Decode only the compiler-owned repeated stream candidate with existing
/// one-byte response semantics and no mapping. The consumed schedules are
/// bounded; any supplied unused suffix is borrowed, not read or allocated.
/// Missing responses, traps, fuel exhaustion and unrecognized layouts are
/// inconclusive errors. This is a finite observation, not native admission.
fn model_repeated_stream_fixture_inner(
    bytes: &[u8],
    fuel: u64,
    frame: RepeatedStreamFixtureFrame,
    reads: &[Stdin],
    writes: &[ReportWriteReply],
    progress: &byte_stdio::ScheduleProgress,
) -> Result<RepeatedStreamFixtureObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 {
        return err("repeated fixture budget exceeded (inconclusive)");
    }
    let ranges = fixed_fixture_symbols(
        bytes,
        [
            (b"rable_fn_0\0" as &[u8], 0x02),
            (b"rable_fn_1\0", 0x02),
            (b"rable_main\0", 0x12),
            (b"rable_io_read_byte\0", 0x12),
            (b"rable_io_write_byte\0", 0x12),
        ],
    )?;
    let mut watch = RepeatedWatch::new(ranges, frame)?;
    let (elf, _, stream, _, _) = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new(0)?),
        None,
        Some(byte_stdio::StreamEnvironment::new_repeated_report_observed(
            reads, writes, progress,
        )),
        None,
        None,
        Some(CallWatch::RepeatedStreamFixture(&mut watch)),
    )?;
    finish_repeated(watch, elf, stream, reads, writes)
}

fn finish_repeated(
    watch: RepeatedWatch,
    elf: ElfObservation,
    stream: Option<super::byte_stdio::StreamEnvironment<'_>>,
    reads: &[Stdin],
    writes: &[ReportWriteReply],
) -> Result<RepeatedStreamFixtureObservation, String> {
    let Phase::Stopped(stop) = watch.phase else {
        return err("repeated fixture did not reach terminal stop");
    };
    if watch.pending.is_some()
        || !watch.frame.as_ref().is_some_and(|f| f.returned)
        || elf.exit_arg != stop as u64
    {
        return err("repeated fixture did not complete caller/stop observation");
    }
    let env = stream.ok_or("missing repeated stream observation")?;
    let actual_reads = env.reads;
    let actual_writes = env
        .report
        .ok_or("missing repeated report observation")?
        .events;
    if watch.lines.len() > MAX_LINES
        || actual_reads.len() > MAX_READS
        || actual_writes.len() > MAX_WRITES
    {
        return err("repeated observation exceeded its bound");
    }
    Ok(RepeatedStreamFixtureObservation {
        elf,
        initial: watch.initial.ok_or("missing repeated initializer")?,
        lines: watch.lines,
        final_state: watch
            .final_state
            .ok_or("missing repeated final committed region")?,
        stop,
        unused_reads: reads.len() - actual_reads.len(),
        unused_writes: writes.len() - actual_writes.len(),
        reads: actual_reads,
        writes: actual_writes,
    })
}

/// Same retained original repeated stream image and one CPU. The private
/// conditional source/stack adjunct is conjunctive, never an alternate
/// execution or weaker outer gate.
#[doc(hidden)]
pub fn model_repeated_own_stream_copy_elf(
    bytes: &[u8],
    fuel: u64,
    frame: RepeatedStreamFixtureFrame,
    reads: &[Stdin],
    writes: &[ReportWriteReply],
    closure: &super::OwnFoldCopyPlan,
    stack: &super::StackedCopyPlan,
) -> Result<OwnRepeatedStreamObservation, RepeatedStreamModelError> {
    model_repeated_own_stream_copy_elf_at_cutpoint(
        bytes, fuel, frame, reads, writes, closure, stack, None,
    )
}

/// Same one-CPU model plus an optional explicit original source cutpoint.
/// It can only narrow the existing observer: malformed inputs, terminal
/// replies and any earlier errors never turn into an accepted suspension.
#[allow(clippy::too_many_arguments)]
#[doc(hidden)]
pub fn model_repeated_own_stream_copy_elf_at_cutpoint(
    bytes: &[u8],
    fuel: u64,
    frame: RepeatedStreamFixtureFrame,
    reads: &[Stdin],
    writes: &[ReportWriteReply],
    closure: &super::OwnFoldCopyPlan,
    stack: &super::StackedCopyPlan,
    cutpoint: Option<&OwnStreamCutpoint>,
) -> Result<OwnRepeatedStreamObservation, RepeatedStreamModelError> {
    let reject = RepeatedStreamModelError::Rejected;
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 {
        return Err(reject(
            "own repeated fixture budget exceeded (inconclusive)".into(),
        ));
    }
    let ranges = fixed_fixture_symbols(
        bytes,
        [
            (b"rable_fn_0\0" as &[u8], 0x02),
            (b"rable_fn_1\0", 0x02),
            (b"rable_main\0", 0x12),
            (b"rable_io_read_byte\0", 0x12),
            (b"rable_io_write_byte\0", 0x12),
        ],
    )
    .map_err(reject)?;
    let progress = byte_stdio::ScheduleProgress::default();
    let mut watch = OwnStreamWatch::new(ranges, frame, closure, stack, fuel).map_err(reject)?;
    watch.cutpoint = cutpoint;
    let result = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new(0).map_err(reject)?),
        None,
        Some(byte_stdio::StreamEnvironment::new_repeated_report_observed(
            reads, writes, &progress,
        )),
        None,
        None,
        Some(CallWatch::OwnRepeatedStream(&mut watch)),
    );
    let (elf, _, stream, _, _) = match result {
        Ok(v) => v,
        Err(why) => {
            if progress.exhaustion().is_some() {
                // Never reclassify an unfinished or rejected callback as
                // ordinary original read/write exhaustion.
                watch.exhaustion(&progress).map_err(reject)?;
                return Err(RepeatedStreamModelError::classify(why, &progress));
            }
            return Err(reject(why));
        }
    };
    if cutpoint.is_some() {
        return Err(reject(
            "own stream expected suspension, not normal exit".into(),
        ));
    }
    let closure = watch.finish().map_err(reject)?;
    let stream = finish_repeated(watch.outer, elf, stream, reads, writes).map_err(reject)?;
    Ok(OwnRepeatedStreamObservation { stream, closure })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Flags, Image, Reg, STACK_TOP};
    use std::collections::BTreeMap;

    fn descriptor() -> RepeatedStreamFixtureFrame {
        RepeatedStreamFixtureFrame {
            state_types: vec![StreamFixtureScalar::U8, StreamFixtureScalar::I16],
            frame_size: 128,
            slot_offset: 0,
            slot_size: 72,
            init_site: 16,
            step_site: 24,
            read_sites: std::array::from_fn(|i| 32 + (i * 8) as u32),
            write_sites: std::array::from_fn(|i| 168 + (i * 8) as u32),
        }
    }
    fn watch() -> RepeatedWatch {
        RepeatedWatch::new(
            [
                (0x200, 0x210),
                (0x300, 0x310),
                (0x400, 0x600),
                (0x700, 0x710),
                (0x800, 0x810),
            ],
            descriptor(),
        )
        .unwrap()
    }
    const SLOT: u64 = STACK_TOP - 128;
    fn cpu<'a>(reads: &'a [Stdin], writes: &'a [ReportWriteReply]) -> Cpu<'a> {
        let mut cpu = Cpu {
            image: Image {
                entry: 0x100,
                byte_profile: true,
                code: Vec::new(),
                readonly: Vec::new(),
            },
            r: [Reg::default(); 16],
            stack: BTreeMap::new(),
            file_fold_window: None,
            mini_stack: None,
            fixture_result: None,
            repeated_state_slot: None,
            resource_frames: Vec::new(),
            memory: Some(byte_memory::Memory::new(0).unwrap()),
            stdio: None,
            stream: Some(byte_stdio::StreamEnvironment::new_repeated_report(
                reads, writes,
            )),
            bulk: None,
            file: None,
            xmm: [None; 16],
            flags: Flags::default(),
            ip: 0x100,
        };
        cpu.setmem(SLOT, 8, 7).unwrap();
        cpu.setmem(SLOT + 8, 8, (-2i64) as u64).unwrap();
        cpu.repeated_state_slot = Some(ResultSlot::new_repeated(SLOT, 2, SLOT).unwrap());
        cpu
    }
    fn line(input: [u64; 4], stop: bool) -> RepeatedStreamLineObservation {
        RepeatedStreamLineObservation {
            input,
            read_start: 0,
            read_end: 2,
            consumed: 2,
            state: Some(vec![7, (-2i64) as u64]),
            result: Some(vec![8, (-3i64) as u64, 65, 0, 1, 255, u64::from(stop)]),
            write_start: 0,
            write_end: 1,
            committed: false,
        }
    }
    #[test]
    fn input_prefix_and_terminal_distinctions() {
        assert_eq!(completed_input(&[]).unwrap(), None);
        assert_eq!(
            completed_input(&[Stdin::Byte(b'\n')]).unwrap(),
            Some([0, 0, 0, 0])
        );
        assert_eq!(completed_input(&[Stdin::Eof]).unwrap(), Some([0, 0, 0, 2]));
        assert_eq!(
            completed_input(&[Stdin::Byte(255), Stdin::Eof]).unwrap(),
            Some([255, 0, 1, 1])
        );
        assert_eq!(
            completed_input(&[Stdin::Byte(1), Stdin::Error]).unwrap(),
            Some([1, 0, 1, 4])
        );
        let mut full = vec![Stdin::Byte(255); 16];
        assert_eq!(completed_input(&full).unwrap(), None);
        full.push(Stdin::Byte(1));
        assert_eq!(
            completed_input(&full).unwrap(),
            Some([u64::MAX, u64::MAX, 16, 3])
        );
        full[16] = Stdin::Byte(b'\n');
        assert_eq!(
            completed_input(&full).unwrap(),
            Some([u64::MAX, u64::MAX, 16, 0])
        );
        full.push(Stdin::Eof);
        assert!(completed_input(&full).is_err());
    }
    #[test]
    fn actual_committed_slot_requires_every_fresh_cell_and_terminal_precedence() {
        for (kind, stop, expected) in [
            (0, false, Phase::Reading),
            (0, true, Phase::Stopped(RepeatedStreamStop::ApplicationStop)),
            (1, true, Phase::Stopped(RepeatedStreamStop::PartialEof)),
            (3, true, Phase::Stopped(RepeatedStreamStop::Overflow)),
            (4, false, Phase::Stopped(RepeatedStreamStop::ReadError)),
        ] {
            let mut c = cpu(&[], &[]);
            let mut w = watch();
            w.state = vec![7, (-2i64) as u64];
            w.lines.push(line([65, 0, 1, kind], stop));
            w.phase = Phase::Commit;
            c.setmem(SLOT, 8, 8).unwrap();
            w.commit(&mut c).unwrap();
            assert!(w.phase == Phase::Commit);
            assert!(!w.lines[0].committed);
            c.setmem(SLOT + 8, 8, (-3i64) as u64).unwrap();
            w.commit(&mut c).unwrap();
            assert!(w.phase == expected);
            assert!(w.lines[0].committed);
            assert_eq!(w.state, vec![8, (-3i64) as u64]);
        }
        // Even writes of unchanged values before commit are rejected.
        for phase in [
            Phase::Reading,
            Phase::Step,
            Phase::Writing,
            Phase::Stopped(RepeatedStreamStop::WriteFailure),
            Phase::Stopped(RepeatedStreamStop::EmptyEof),
        ] {
            let mut c = cpu(&[], &[]);
            let mut w = watch();
            w.phase = phase;
            c.setmem(SLOT, 8, 7).unwrap();
            assert!(w.commit(&mut c).is_err());
        }
        let mut c = cpu(&[], &[]);
        let mut w = watch();
        w.state = vec![7, (-2i64) as u64];
        w.lines.push(line([65, 0, 1, 0], false));
        w.phase = Phase::Commit;
        c.setmem(SLOT, 8, 8).unwrap();
        c.setmem(SLOT + 8, 8, 3).unwrap();
        assert!(w.commit(&mut c).is_err());
    }
    #[test]
    fn dedicated_bounds_preserve_unused_schedules_and_old_constructor_limits() {
        let reads = vec![Stdin::Byte(1); 545];
        let writes = vec![ReportWriteReply::Success; 513];
        let mut env = byte_stdio::StreamEnvironment::new_repeated_report(&reads, &writes);
        assert!(!env.allow_mapping);
        for _ in 0..544 {
            env.read().unwrap();
        }
        assert!(env.read().is_err());
        assert_eq!(env.reads.len(), 544);
        let out = env.report.as_mut().unwrap();
        for _ in 0..512 {
            out.write(1).unwrap();
        }
        assert!(out.write(1).is_err());
        assert_eq!(out.events.len(), 512);
        let mut old = byte_stdio::StreamEnvironment::new_report(&reads, &writes).unwrap();
        for _ in 0..17 {
            old.read().unwrap();
        }
        assert!(old.read().is_err());
        let out = old.report.as_mut().unwrap();
        for _ in 0..16 {
            out.write(1).unwrap();
        }
        assert!(out.write(1).is_err());
    }
    #[test]
    fn typed_exhaustion_tracks_only_completed_read_and_write_responses() {
        let progress = byte_stdio::ScheduleProgress::default();
        let mut env = byte_stdio::StreamEnvironment::new_repeated_report_observed(
            &[Stdin::Byte(65)],
            &[ReportWriteReply::Success],
            &progress,
        );
        env.read().unwrap();
        env.report.as_mut().unwrap().write(65).unwrap();
        let diagnostic = env.read().unwrap_err();
        assert_eq!(env.reads.len(), 1);
        assert_eq!(env.report.as_ref().unwrap().events.len(), 1);
        let classified = RepeatedStreamModelError::classify(diagnostic.clone(), &progress);
        assert_eq!(
            classified,
            RepeatedStreamModelError::ReadScheduleExhausted {
                completed_reads: 1,
                completed_writes: 1,
                diagnostic: diagnostic.clone(),
            }
        );
        assert_eq!(classified.to_string(), diagnostic);
        assert_eq!(classified.into_diagnostic(), diagnostic);

        let progress = byte_stdio::ScheduleProgress::default();
        let mut env = byte_stdio::StreamEnvironment::new_repeated_report_observed(
            &[Stdin::Byte(10), Stdin::Byte(65)],
            &[ReportWriteReply::Success],
            &progress,
        );
        env.read().unwrap();
        env.read().unwrap();
        let writes = env.report.as_mut().unwrap();
        writes.write(1).unwrap();
        let diagnostic = writes.write(2).unwrap_err();
        assert_eq!(writes.events.len(), 1);
        assert_eq!(
            RepeatedStreamModelError::classify(diagnostic.clone(), &progress),
            RepeatedStreamModelError::WriteScheduleExhausted {
                completed_reads: 2,
                completed_writes: 1,
                diagnostic,
            }
        );
    }

    #[test]
    fn other_failures_are_not_typed_schedule_exhaustion() {
        // Even a coincidentally identical diagnostic cannot grant a typed
        // exhaustion without an actual missing response lookup.
        let progress = byte_stdio::ScheduleProgress::default();
        let text = "stream read schedule exhausted (inconclusive)".to_owned();
        assert_eq!(
            RepeatedStreamModelError::classify(text.clone(), &progress),
            RepeatedStreamModelError::Rejected(text)
        );

        let reads = vec![Stdin::Byte(1); 544];
        let writes = vec![ReportWriteReply::Success; 512];
        let mut env =
            byte_stdio::StreamEnvironment::new_repeated_report_observed(&reads, &writes, &progress);
        for _ in 0..544 {
            env.read().unwrap();
        }
        let diagnostic = env.read().unwrap_err();
        assert_eq!(
            RepeatedStreamModelError::classify(diagnostic.clone(), &progress),
            RepeatedStreamModelError::Rejected(diagnostic)
        );
        let out = env.report.as_mut().unwrap();
        for _ in 0..512 {
            out.write(1).unwrap();
        }
        let diagnostic = out.write(1).unwrap_err();
        assert_eq!(
            RepeatedStreamModelError::classify(diagnostic.clone(), &progress),
            RepeatedStreamModelError::Rejected(diagnostic)
        );

        let progress = byte_stdio::ScheduleProgress::default();
        let mut env = byte_stdio::StreamEnvironment::new_repeated_report_observed(
            &[],
            &[ReportWriteReply::Error],
            &progress,
        );
        let out = env.report.as_mut().unwrap();
        out.write(1).unwrap();
        let diagnostic = out.write(1).unwrap_err();
        assert_eq!(
            RepeatedStreamModelError::classify(diagnostic.clone(), &progress),
            RepeatedStreamModelError::Rejected(diagnostic)
        );

        // The public wrappers retain exact diagnostics for a malformed image
        // and a budget rejection even with empty schedules.
        for fuel in [0, 5_000_001] {
            let typed =
                model_repeated_stream_fixture_elf_checked(&[], fuel, descriptor(), &[], &[])
                    .unwrap_err();
            let legacy =
                model_repeated_stream_fixture_elf(&[], fuel, descriptor(), &[], &[]).unwrap_err();
            assert_eq!(typed, RepeatedStreamModelError::Rejected(legacy));
        }
    }

    #[test]
    fn malformed_descriptor_and_narrow_scalar_reject() {
        let good = descriptor();
        assert!(good.valid(512).is_ok());
        let mut bad = good.clone();
        bad.state_types.clear();
        assert!(bad.valid(512).is_err());
        let mut bad = good.clone();
        bad.read_sites[1] = bad.step_site;
        assert!(bad.valid(512).is_err());
        let mut bad = good.clone();
        bad.slot_offset = 64;
        assert!(bad.valid(512).is_err());
        assert!(good.canonical(&[255, (-32768i64) as u64]));
        assert!(!good.canonical(&[256, 0]));
        assert!(!good.canonical(&[0, 32768]));
        assert!(slot_words(&[1, 2], 2).is_err());
        assert!(slot_words(&[1, 2, 0, 0, 17, 0, 0], 2).is_err());
    }
}
