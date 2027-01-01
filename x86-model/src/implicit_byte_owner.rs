//! Separate fixed implicit byte-owner actual decoded observation. No new
//! instructions, syscalls, generic pointers or legacy policy widening. The
//! caller supplies authenticated relative compiler-owned packet/call ranges,
//! and independently compares original source effects after this observation.
use super::{
    CallWatch, Cpu, ElfObservation, Instruction, M, R, byte_memory, byte_stdio, err, model_observed,
};
use byte_memory::ResourceFixtureAllocation as A;
use byte_stdio::{Stdin, StdioPolicy, Stdout, WriteObservation};
use std::collections::{BTreeMap, BTreeSet};
type ResultOf<T> = Result<T, String>;
const MAX_EVENTS: usize = 256;
const SAVED: [R; 6] = [R::RBX, R::RBP, R::R12, R::R13, R::R14, R::R15];
const MISSING: &str = "implicit observer exact missing source response";
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Runtime {
    New,
    Grow,
    Push,
    Read,
    Len,
    Cap,
    Release,
    Utf8,
    Append,
    ReadStdin,
    WriteStdout,
}
impl Runtime {
    fn signature(self) -> (&'static [u8], usize) {
        match self {
            Self::New => (b"rable_buffer_new\0", 1),
            Self::Grow => (b"rable_buffer_grow\0", 2),
            Self::Push => (b"rable_buffer_push\0", 2),
            Self::Read => (b"rable_buffer_read\0", 2),
            Self::Len => (b"rable_buffer_len\0", 1),
            Self::Cap => (b"rable_buffer_cap\0", 1),
            Self::Release => (b"rable_buffer_release\0", 1),
            Self::Utf8 => (b"rable_buffer_utf8_valid\0", 1),
            Self::Append => (b"rable_buffer_append_from\0", 4),
            Self::ReadStdin => (b"rable_io_read_byte\0", 0),
            Self::WriteStdout => (b"rable_io_write_byte\0", 1),
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PacketKind {
    Operation,
    Edge,
    Return,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Packet {
    pub id: u16,
    pub start: u32,
    pub end: u32,
    pub kind: PacketKind,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CallSite {
    pub packet: u16,
    pub offset: u32,
    pub runtime: Runtime,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Plan {
    pub frame_bytes: u32,
    pub locals: u16,
    pub packets: Vec<Packet>,
    pub calls: Vec<CallSite>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Replies {
    pub allocations: Vec<A>,
    pub read: Option<Stdin>,
    pub write: Option<Stdout>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StorageEvent {
    Allocate { requested: u64, base: Option<u64> },
    Write { base: u64, offset: u64, byte: u8 },
    Release { base: u64, capacity: u64 },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Buffer {
    pub token: u64,
    pub base: u64,
    pub capacity: u64,
    pub initialized: Vec<u8>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Snapshot {
    pub words: Vec<Option<u64>>,
    pub mappings: Vec<Buffer>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Flow {
    Next,
    Edge { target: u32 },
    Return(u64),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RuntimeCall {
    pub offset: u32,
    pub runtime: Runtime,
    pub args: Vec<u64>,
    pub reply: u64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Event {
    pub packet: u16,
    pub before: Snapshot,
    pub after: Snapshot,
    pub storage: Vec<StorageEvent>,
    pub calls: Vec<RuntimeCall>,
    pub read: Option<Stdin>,
    pub write: Option<WriteObservation>,
    pub flow: Flow,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Need {
    Allocation(u64),
    Read,
    Write,
}
/// Actual virtual stdio registers and initialized scratch byte immediately
/// before a missing response. Not a completed read/write or host IO.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PendingStdioAttempt {
    pub descriptor: u64,
    pub stack_pointer: u64,
    pub scratch_address: u64,
    pub count: u64,
    pub scratch_byte: u8,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PendingObservation {
    pub packet: u16,
    pub need: Need,
    pub state: Snapshot,
    pub storage: Vec<StorageEvent>,
    pub calls: Vec<RuntimeCall>,
    pub pending_call: RuntimeCallEntry,
    pub stdio_attempt: Option<PendingStdioAttempt>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RuntimeCallEntry {
    pub offset: u32,
    pub runtime: Runtime,
    pub args: Vec<u64>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Completion {
    Returned {
        elf: ElfObservation,
        read: Option<Stdin>,
        write: Option<WriteObservation>,
    },
    Missing(PendingObservation),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Observation {
    pub events: Vec<Event>,
    pub completion: Completion,
}
#[derive(Clone, Copy)]
struct Handle {
    base: u64,
    cap: u64,
    len: usize,
}
struct Pending {
    entry: RuntimeCallEntry,
    return_to: u64,
    sp: u64,
    saved: [u64; 6],
    storage_start: usize,
}
struct Active {
    before: Snapshot,
    calls: Vec<RuntimeCall>,
    read_before: Option<Stdin>,
    write_before: Option<WriteObservation>,
}
pub(super) struct Watch {
    main: (u64, u64),
    calls: BTreeMap<u32, CallSite>,
    targets: BTreeMap<Runtime, u64>,
    plan: Plan,
    replies: Replies,
    index: usize,
    base: Option<u64>,
    entry_sp: u64,
    return_to: u64,
    main_saved: [u64; 6],
    handles: BTreeMap<u64, Handle>,
    retired: BTreeSet<u64>,
    active: Option<Active>,
    pending: Option<Pending>,
    events: Vec<Event>,
    returned: Option<u64>,
    missing: Option<PendingObservation>,
}
fn saved(cpu: &Cpu<'_>) -> ResultOf<[u64; 6]> {
    let mut out = [0; 6];
    for (i, r) in SAVED.into_iter().enumerate() {
        out[i] = cpu.reg(r)?;
    }
    Ok(out)
}
fn mem<'c>(cpu: &'c Cpu<'_>) -> ResultOf<&'c byte_memory::Memory> {
    cpu.memory
        .as_ref()
        .ok_or("implicit model memory missing".into())
}
fn mem_mut<'c>(cpu: &'c mut Cpu<'_>) -> ResultOf<&'c mut byte_memory::Memory> {
    cpu.memory
        .as_mut()
        .ok_or("implicit model memory missing".into())
}
fn io(cpu: &Cpu<'_>) -> (Option<Stdin>, Option<WriteObservation>) {
    cpu.stdio
        .as_ref()
        .map_or((None, None), |s| (s.read, s.write))
}
impl Watch {
    pub(super) fn entry(&self) -> u64 {
        self.main.0
    }
    fn relative(&self, pc: u64) -> ResultOf<u32> {
        u32::try_from(
            pc.checked_sub(self.main.0)
                .ok_or("implicit PC before main")?,
        )
        .map_err(|_| "implicit PC outside range".into())
    }
    fn snapshot(&self, cpu: &Cpu<'_>) -> ResultOf<Snapshot> {
        let base = self.base.ok_or("implicit caller frame absent")?;
        let mut words = vec![];
        for i in 0..u64::from(self.plan.locals) {
            let address = base
                .checked_sub((i + 1) * 8)
                .ok_or("implicit frame slot underflow")?;
            Cpu::stack_range(address, 8)?;
            let mut raw = [0; 8];
            let mut present = 0;
            for (off, b) in raw.iter_mut().enumerate() {
                if let Some(value) = cpu.stack.get(&(address + off as u64)) {
                    present += 1;
                    *b = *value;
                }
            }
            words.push(match present {
                0 => None,
                8 => Some(u64::from_le_bytes(raw)),
                _ => return err("partially initialized implicit source word"),
            });
        }
        let memory = mem(cpu)?;
        if memory.implicit_map_count()? != self.handles.len() {
            return err("implicit live map/token count differs");
        }
        let mappings = self
            .handles
            .iter()
            .map(|(&token, h)| {
                Ok(Buffer {
                    token,
                    base: h.base,
                    capacity: h.cap,
                    initialized: memory.implicit_snapshot(h.base, h.cap, h.len)?,
                })
            })
            .collect::<ResultOf<Vec<_>>>()?;
        Ok(Snapshot { words, mappings })
    }
    fn frame(&self, cpu: &Cpu<'_>) -> ResultOf<()> {
        let base = self.base.ok_or("implicit frame absent")?;
        if cpu.reg(R::RBP)? != base
            || cpu.reg(R::RSP)?
                != base
                    .checked_sub(u64::from(self.plan.frame_bytes))
                    .ok_or("implicit frame extent")?
        {
            return err("implicit caller stack geometry differs");
        }
        Ok(())
    }
    fn start(&mut self, cpu: &mut Cpu<'_>) -> ResultOf<()> {
        self.frame(cpu)?;
        let before = self.snapshot(cpu)?;
        let (read_before, write_before) = io(cpu);
        mem_mut(cpu)?.implicit_begin()?;
        self.active = Some(Active {
            before,
            calls: vec![],
            read_before,
            write_before,
        });
        Ok(())
    }
    fn finish_packet(&mut self, cpu: &mut Cpu<'_>, flow: Flow) -> ResultOf<()> {
        if self.pending.is_some() {
            return err("implicit packet ended inside runtime call");
        }
        let after = self.snapshot(cpu)?;
        let storage = mem_mut(cpu)?.implicit_finish()?;
        let a = self.active.take().ok_or("implicit packet inactive")?;
        let (read, write) = io(cpu);
        if a.read_before.is_some() && read != a.read_before
            || a.write_before.is_some() && write != a.write_before
        {
            return err("implicit previous stdio observation changed");
        }
        let p = *self
            .plan
            .packets
            .get(self.index)
            .ok_or("implicit source path exhausted")?;
        self.events.push(Event {
            packet: p.id,
            before: a.before,
            after,
            storage,
            calls: a.calls,
            read: if read != a.read_before { read } else { None },
            write: if write != a.write_before { write } else { None },
            flow,
        });
        self.index += 1;
        Ok(())
    }
    fn handle(&self, token: u64) -> ResultOf<Handle> {
        self.handles
            .get(&token)
            .copied()
            .ok_or("implicit unknown or retired owner token".into())
    }
    fn allocate_event(
        events: &[StorageEvent],
        requested: u64,
        success: bool,
    ) -> ResultOf<Option<u64>> {
        let mut all = events.iter().filter_map(|e| {
            if let StorageEvent::Allocate {
                requested: size,
                base,
            } = e
            {
                Some((*size, *base))
            } else {
                None
            }
        });
        let (size, base) = all.next().ok_or("implicit actual allocation absent")?;
        if all.next().is_some() || size != requested || base.is_some() != success {
            return err("implicit allocation actual event differs");
        }
        Ok(base)
    }
    fn actual_reply(&mut self, cpu: &Cpu<'_>, p: &Pending, reply: u64) -> ResultOf<()> {
        let memory = mem(cpu)?;
        let events = memory
            .implicit_events()?
            .get(p.storage_start..)
            .ok_or("implicit call storage slice")?;
        let a = &p.entry.args;
        let status = |ok: bool| if ok { 0 } else { (-7i64) as u64 };
        match p.entry.runtime {
            Runtime::New => {
                let cap = a[0];
                if !(1..=64).contains(&cap) {
                    return err("implicit new outside fixed cap");
                }
                let success = reply > 0 && reply <= i64::MAX as u64;
                let base = Self::allocate_event(events, cap, success)?;
                if let Some(base) = base {
                    if self.handles.contains_key(&reply) || self.retired.contains(&reply) {
                        return err("implicit native token reused");
                    }
                    self.handles.insert(reply, Handle { base, cap, len: 0 });
                } else if reply != status(false) {
                    return err("implicit new denial status differs");
                }
            }
            Runtime::Grow => {
                let (token, cap) = (a[0], a[1]);
                let mut h = self.handle(token)?;
                if cap <= h.cap || cap > 64 {
                    return err("implicit grow request outside fixed increasing cap");
                }
                let success = reply == 0;
                let base = Self::allocate_event(events, cap, success)?;
                if let Some(base) = base {
                    h.base = base;
                    h.cap = cap;
                    self.handles.insert(token, h);
                } else if reply != status(false) {
                    return err("implicit grow denial status differs");
                }
            }
            Runtime::Push => {
                let mut h = self.handle(a[0])?;
                if a[1] > 255 {
                    return err("implicit push byte differs");
                }
                if h.len as u64 == h.cap {
                    if reply != (-4i64) as u64 {
                        return err("implicit full push status differs");
                    }
                } else {
                    if reply != 0 {
                        return err("implicit push status differs");
                    }
                    h.len += 1;
                    self.handles.insert(a[0], h);
                }
            }
            Runtime::Read => {
                let h = self.handle(a[0])?;
                let bytes = memory.implicit_snapshot(h.base, h.cap, h.len)?;
                if usize::try_from(a[1])
                    .ok()
                    .and_then(|i| bytes.get(i))
                    .copied()
                    .map(u64::from)
                    != Some(reply)
                {
                    return err("implicit actual indexed byte result differs");
                }
            }
            Runtime::Len => {
                if reply != self.handle(a[0])?.len as u64 {
                    return err("implicit actual length differs");
                }
            }
            Runtime::Cap => {
                if reply != self.handle(a[0])?.cap {
                    return err("implicit actual capacity differs");
                }
            }
            Runtime::Utf8 => {
                let h = self.handle(a[0])?;
                let bytes = memory.implicit_snapshot(h.base, h.cap, h.len)?;
                if reply != u64::from(std::str::from_utf8(&bytes).is_ok()) {
                    return err("implicit actual utf8 validity differs");
                }
            }
            Runtime::Append => {
                let (target, source, start, count) = (a[0], a[1], a[2], a[3]);
                if target == source || start != 0 || count == 0 {
                    return err("implicit append distinct full prefix ABI differs");
                }
                let mut d = self.handle(target)?;
                let s = self.handle(source)?;
                if count != s.len as u64 {
                    return err("implicit append actual source length differs");
                }
                let needed = (d.len as u64)
                    .checked_add(count)
                    .filter(|n| *n <= 64)
                    .ok_or("implicit append fixed extent exceeded")?;
                if needed > d.cap {
                    let success = reply == 0;
                    if let Some(base) = Self::allocate_event(events, needed, success)? {
                        d.cap = needed;
                        d.base = base;
                    } else if reply != status(false) {
                        return err("implicit append allocation denial differs");
                    }
                } else if reply != 0 {
                    return err("implicit in-capacity append failed");
                }
                if reply == 0 {
                    d.len = needed as usize;
                    self.handles.insert(target, d);
                }
            }
            Runtime::Release => {
                let h = self.handle(a[0])?;
                if reply != 0
                    || !events.contains(&StorageEvent::Release {
                        base: h.base,
                        capacity: h.cap,
                    })
                {
                    return err("implicit actual release differs");
                }
                self.handles.remove(&a[0]);
                self.retired.insert(a[0]);
            }
            Runtime::ReadStdin => {
                let want = match io(cpu).0.ok_or("implicit actual stdin absent")? {
                    Stdin::Byte(b) => b.into(),
                    Stdin::Eof => 256,
                    Stdin::Error => 257,
                };
                if reply != want {
                    return err("implicit actual stdin wire differs");
                }
            }
            Runtime::WriteStdout => {
                let observed = io(cpu).1.ok_or("implicit actual stdout absent")?;
                if a[0] != u64::from(observed.byte)
                    || reply
                        != if observed.outcome == Stdout::Success {
                            0
                        } else {
                            u64::MAX
                        }
                {
                    return err("implicit actual stdout wire differs");
                }
            }
        }
        if memory.implicit_map_count()? != self.handles.len() {
            return err("implicit runtime left extra or missing backing mapping");
        }
        Ok(())
    }
    fn missing_response(
        &mut self,
        cpu: &Cpu<'_>,
        need: Need,
        stdio_attempt: Option<PendingStdioAttempt>,
    ) -> ResultOf<()> {
        let p = self
            .pending
            .as_ref()
            .ok_or("implicit pending runtime absent")?;
        let active = self
            .active
            .as_ref()
            .ok_or("implicit missing outside packet")?;
        let current = self.plan.packets[self.index];
        let state = self.snapshot(cpu)?;
        let storage = mem(cpu)?.implicit_events()?.to_vec();
        if !storage.is_empty()
            || state != active.before
            || self.index + 1 != self.plan.packets.len()
        {
            return err("implicit missing response altered committed source state or path");
        }
        let (read, write) = io(cpu);
        if mem(cpu)?.implicit_remaining()? != 0
            || read.is_some() != self.replies.read.is_some()
            || write.is_some() != self.replies.write.is_some()
        {
            return err("implicit unused responses before missing boundary");
        }
        self.missing = Some(PendingObservation {
            packet: current.id,
            need,
            state,
            storage,
            calls: active.calls.clone(),
            pending_call: p.entry.clone(),
            stdio_attempt,
        });
        Err(MISSING.into())
    }
    fn syscall(&mut self, cpu: &Cpu<'_>) -> ResultOf<()> {
        let n = cpu.reg(R::RAX)?;
        let pending = self
            .pending
            .as_ref()
            .ok_or("unexpected implicit syscall outside runtime")?;
        match n {
            9 => {
                let len = cpu.reg(R::RSI)?;
                if cpu.reg(R::RDI)? != 0
                    || !(1..=64).contains(&len)
                    || cpu.reg(R::RDX)? != 3
                    || cpu.reg(R::R10)? != 0x22
                    || cpu.reg(R::R8)? != u64::MAX
                    || cpu.reg(R::R9)? != 0
                {
                    return err("implicit raw mmap ABI differs");
                }
                let args = &pending.entry.args;
                let requested = match pending.entry.runtime {
                    Runtime::New => args[0],
                    Runtime::Grow => args[1],
                    Runtime::Append => (self.handle(args[0])?.len as u64)
                        .checked_add(args[3])
                        .ok_or("implicit append extent")?,
                    _ => return err("implicit allocation from unexpected runtime"),
                };
                if len != requested {
                    return err("implicit actual mapping request differs");
                }
                if mem(cpu)?.implicit_remaining()? == 0 {
                    return self.missing_response(cpu, Need::Allocation(len), None);
                }
            }
            11 => {
                if !matches!(
                    pending.entry.runtime,
                    Runtime::Grow | Runtime::Append | Runtime::Release
                ) {
                    return err("implicit release from unexpected runtime");
                }
                let old = self.handle(pending.entry.args[0])?;
                if cpu.reg(R::RDI)? != old.base || cpu.reg(R::RSI)? != old.cap {
                    return err("implicit actual old mapping release differs");
                }
            }
            0 | 1 => {
                if cpu.reg(R::RDI)? != n
                    || cpu.reg(R::RDX)? != 1
                    || pending.entry.runtime
                        != if n == 0 {
                            Runtime::ReadStdin
                        } else {
                            Runtime::WriteStdout
                        }
                {
                    return err("implicit actual raw stdio ABI differs");
                }
                Cpu::stack_range(cpu.reg(R::RSI)?, 1)?;
                if (n == 0 && self.replies.read.is_none())
                    || (n == 1 && self.replies.write.is_none())
                {
                    // The early typed stop bypasses the common syscall
                    // implementation. Apply its precise scratch-address and
                    // initialized-byte preconditions *before* stopping,
                    // also checking the exact original stdio input word.
                    let scratch_address = cpu.reg(R::RSI)?;
                    let stack_pointer = cpu.reg(R::RSP)?;
                    if stack_pointer.checked_sub(1) != Some(scratch_address) {
                        return err("implicit missing stdio scratch is not rsp-1");
                    }
                    let scratch_byte = *cpu
                        .stack
                        .get(&scratch_address)
                        .ok_or("implicit missing stdio scratch byte is unspecified")?;
                    let exact = if n == 0 {
                        pending.entry.args.is_empty() && scratch_byte == 0
                    } else {
                        pending.entry.args.as_slice() == [u64::from(scratch_byte)]
                    };
                    if !exact {
                        return err("implicit missing stdio scratch byte differs");
                    }
                    let attempt = PendingStdioAttempt {
                        descriptor: cpu.reg(R::RDI)?,
                        stack_pointer,
                        scratch_address,
                        count: cpu.reg(R::RDX)?,
                        scratch_byte,
                    };
                    return self.missing_response(
                        cpu,
                        if n == 0 { Need::Read } else { Need::Write },
                        Some(attempt),
                    );
                }
            }
            _ => return err("implicit unexpected runtime syscall"),
        }
        Ok(())
    }
    pub(super) fn before(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> ResultOf<()> {
        if self.pending.is_some() {
            if (self.main.0..self.main.1).contains(&cpu.ip) {
                return err("implicit runtime reentered caller");
            }
            if i.mnemonic() == M::Syscall {
                self.syscall(cpu)?;
            }
            return Ok(());
        }
        if !(self.main.0..self.main.1).contains(&cpu.ip) {
            if i.mnemonic() == M::Syscall && (self.returned.is_none() || cpu.reg(R::RAX)? != 60) {
                return err("implicit unexpected outside-caller syscall");
            }
            return Ok(());
        }
        if i.mnemonic() == M::Syscall {
            return err("implicit unmediated caller syscall");
        }
        if self.base.is_none() {
            return err("implicit main entry not observed");
        }
        // Pre-prologue is the exact fixed entry prefix only. The first
        // source packet begins immediately after the normal frame setup.
        if self.active.is_none()
            && self.index == 0
            && self.relative(cpu.ip)? < self.plan.packets[0].start
        {
            return Ok(());
        }
        if self.returned.is_some() {
            return err("implicit caller reentered");
        }
        Ok(())
    }
    pub(super) fn entered(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> ResultOf<()> {
        if self.base.is_none() && cpu.ip == self.main.0 {
            if i.mnemonic() != M::Call {
                return err("implicit main not directly called");
            }
            self.entry_sp = cpu.reg(R::RSP)?;
            if self.entry_sp % 16 != 8 {
                return err("implicit main entry alignment");
            }
            self.base = Some(self.entry_sp.checked_sub(8).ok_or("implicit RBP base")?);
            self.return_to = i.next_ip();
            self.main_saved = saved(cpu)?;
            return Ok(());
        }
        if let Some(p) = self.pending.take() {
            if cpu.ip == p.return_to {
                if i.mnemonic() != M::Ret || cpu.reg(R::RSP)? != p.sp || saved(cpu)? != p.saved {
                    return err("implicit runtime return ABI differs");
                }
                let reply = cpu.reg(R::RAX)?;
                self.actual_reply(cpu, &p, reply)?;
                self.active
                    .as_mut()
                    .ok_or("implicit runtime outside source packet")?
                    .calls
                    .push(RuntimeCall {
                        offset: p.entry.offset,
                        runtime: p.entry.runtime,
                        args: p.entry.args,
                        reply,
                    });
                return Ok(());
            } else {
                if (self.main.0..self.main.1).contains(&cpu.ip) {
                    return err("implicit runtime bypassed actual continuation");
                }
                self.pending = Some(p);
                return Ok(());
            }
        }
        if self.base.is_none() || self.returned.is_some() {
            return Ok(());
        }
        if self.active.is_some() {
            let p = self.plan.packets[self.index];
            let prev = self.relative(i.ip())?;
            if i.mnemonic() == M::Call {
                let c = *self
                    .calls
                    .get(&prev)
                    .ok_or("implicit unexpected source CALL")?;
                if c.packet != p.id || cpu.ip != self.targets[&c.runtime] {
                    return err("implicit actual runtime E8 target differs");
                }
                let sp = cpu
                    .reg(R::RSP)?
                    .checked_add(8)
                    .ok_or("implicit runtime caller SP")?;
                if sp % 16 != 0 || sp != self.base.unwrap() - u64::from(self.plan.frame_bytes) {
                    return err("implicit runtime call frame alignment differs");
                }
                let args = [R::RDI, R::RSI, R::RDX, R::RCX]
                    .into_iter()
                    .take(c.runtime.signature().1)
                    .map(|r| cpu.reg(r))
                    .collect::<ResultOf<Vec<_>>>()?;
                let storage_start = mem(cpu)?.implicit_events()?.len();
                self.pending = Some(Pending {
                    entry: RuntimeCallEntry {
                        offset: prev,
                        runtime: c.runtime,
                        args,
                    },
                    return_to: i.next_ip(),
                    sp,
                    saved: saved(cpu)?,
                    storage_start,
                });
                return Ok(());
            }
            match p.kind {
                PacketKind::Operation if cpu.ip == self.main.0 + u64::from(p.end) => {
                    self.frame(cpu)?;
                    self.finish_packet(cpu, Flow::Next)?;
                }
                PacketKind::Edge if i.mnemonic() == M::Jmp => {
                    let offset = self.relative(cpu.ip)?;
                    if offset < p.start || offset >= p.end {
                        let next = self
                            .plan
                            .packets
                            .get(self.index + 1)
                            .ok_or("implicit edge missing target packet")?;
                        if offset != next.start {
                            return err("implicit actual source edge differs");
                        }
                        self.frame(cpu)?;
                        self.finish_packet(cpu, Flow::Edge { target: offset })?;
                    }
                }
                PacketKind::Return if i.mnemonic() == M::Ret => {
                    if cpu.ip != self.return_to
                        || cpu.reg(R::RSP)? != self.entry_sp + 8
                        || saved(cpu)? != self.main_saved
                    {
                        return err("implicit main return ABI differs");
                    }
                    let returned = cpu.reg(R::RAX)?;
                    self.finish_packet(cpu, Flow::Return(returned))?;
                    if self.index != self.plan.packets.len() || !self.handles.is_empty() {
                        return err("implicit return did not finish exact source path or cleanup");
                    }
                    self.returned = Some(returned);
                    return Ok(());
                }
                _ => {}
            }
            if self.active.is_some() {
                if !(self.main.0 + u64::from(p.start)..self.main.0 + u64::from(p.end))
                    .contains(&cpu.ip)
                {
                    return err("implicit instruction escaped source packet");
                }
                return Ok(());
            }
        }
        // All zero-byte source operations at this exact boundary complete in
        // source order without consuming or inventing a machine instruction.
        while self.active.is_none() {
            let Some(p) = self.plan.packets.get(self.index).copied() else {
                return err("implicit source packet catalog exhausted");
            };
            let start = self.main.0 + u64::from(p.start);
            if cpu.ip < start && self.index == 0 {
                return Ok(());
            }
            if cpu.ip != start {
                return err("implicit actual source packet entry differs");
            }
            self.start(cpu)?;
            if p.start == p.end {
                if p.kind != PacketKind::Operation {
                    return err("zero-length terminal packet");
                }
                self.finish_packet(cpu, Flow::Next)?;
            } else {
                break;
            }
        }
        Ok(())
    }
    pub(super) fn finish(&self, cpu: &Cpu<'_>, exit: u64) -> ResultOf<()> {
        if self.returned != Some(exit)
            || self.pending.is_some()
            || self.active.is_some()
            || !self.handles.is_empty()
            || mem(cpu)?.implicit_remaining() != Ok(0)
            || mem(cpu)?.implicit_map_count() != Ok(0)
        {
            return err("implicit ordinary exit/cleanup/reply completeness differs");
        }
        let (read, write) = io(cpu);
        if read.is_some() != self.replies.read.is_some()
            || write.is_some() != self.replies.write.is_some()
        {
            return err("implicit unused stdio responses");
        }
        Ok(())
    }
}
/// Observe only fixed original implicit owner images, relative compiler-owned
/// packet/call catalog, and the explicit short independent response prefix.
#[doc(hidden)]
pub fn model_implicit_byte_owner(
    bytes: &[u8],
    fuel: u64,
    plan: Plan,
    replies: Replies,
) -> ResultOf<Observation> {
    if bytes.len() > 16 * 1024 * 1024
        || fuel > 5_000_000
        || replies.allocations.len() > 4
        || plan.locals > 256
        || plan.frame_bytes != (u32::from(plan.locals + 3) * 8 + 15) & !15
        || plan.packets.is_empty()
        || plan.packets.len() > MAX_EVENTS
        || plan.calls.len() > 4 * 4096 + 256
    {
        return err("implicit private model fixed envelope exceeds bound");
    }
    let mut names = vec![b"rable_main\0".as_slice()];
    let runtimes: BTreeSet<_> = plan.calls.iter().map(|c| c.runtime).collect();
    names.extend(runtimes.iter().map(|r| r.signature().0));
    let ranges = super::closed_resource_fixture::bounded_resource_symbols(bytes, &names, 0)?;
    let main = ranges[0];
    let targets = runtimes
        .into_iter()
        .zip(ranges.into_iter().skip(1).map(|(start, _)| start))
        .collect();
    if plan.packets[0].start != 11
        || plan
            .packets
            .iter()
            .any(|p| p.start > p.end || u64::from(p.end) > main.1 - main.0)
        || plan
            .packets
            .iter()
            .map(|p| p.id)
            .collect::<BTreeSet<_>>()
            .len()
            != plan.packets.len()
    {
        return err("implicit exact source packet geometry differs");
    }
    let mut calls = BTreeMap::new();
    for &c in &plan.calls {
        if u64::from(c.offset) + 5 > main.1 - main.0 || calls.insert(c.offset, c).is_some() {
            return err("implicit call offset catalog differs");
        }
    }
    let stdio = Some(byte_stdio::Environment::new(StdioPolicy {
        stdin: replies.read.unwrap_or(Stdin::Eof),
        stdout: replies.write.unwrap_or(Stdout::Error),
        allow_mmap_at_most: Some(0),
    }));
    // The fallback values above remain inaccessible for missing-reply rows:
    // before() observes the actual syscall and stops before executing it.
    let mut watch = Watch {
        main,
        calls,
        targets,
        plan,
        replies: replies.clone(),
        index: 0,
        base: None,
        entry_sp: 0,
        return_to: 0,
        main_saved: [0; 6],
        handles: BTreeMap::new(),
        retired: BTreeSet::new(),
        active: None,
        pending: None,
        events: vec![],
        returned: None,
        missing: None,
    };
    let result = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new_implicit_owner(
            &replies.allocations,
        )?),
        stdio,
        None,
        None,
        None,
        Some(CallWatch::ImplicitByteOwner(&mut watch)),
    );
    let completion = match result {
        Ok((elf, stdio, ..)) => {
            if watch.missing.is_some() {
                return err("implicit missing response became normal return");
            }
            let stdio = stdio.ok_or("implicit stdio policy absent")?;
            Completion::Returned {
                elf,
                read: stdio.read,
                write: stdio.write,
            }
        }
        Err(why) if why == MISSING => Completion::Missing(
            watch
                .missing
                .take()
                .ok_or("implicit exact missing record absent")?,
        ),
        Err(why) => return Err(why),
    };
    Ok(Observation {
        events: watch.events,
        completion,
    })
}
