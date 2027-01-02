//! Separate fixed implicit FileBuffer actual decoded observation. No new
//! instructions, syscalls, generic pointers or legacy policy widening. The
//! caller supplies authenticated relative compiler-owned packet/call ranges,
//! and independently compares original source effects after this observation.
use super::{
    CallWatch, Cpu, ElfObservation, Instruction, M, R, byte_memory, err, file_io, model_observed,
};
use byte_memory::ResourceFixtureAllocation as A;
use file_io::{
    DescriptorEvent, FileClosePolicy, FileOpenObservation, FileOpenOutcome, FileOpenPolicy,
    FilePolicy, FileReadObservation, FileReadPolicy,
};
use std::collections::{BTreeMap, BTreeSet};
type ResultOf<T> = Result<T, String>;
const MAX_EVENTS: usize = 256;
const SAVED: [R; 6] = [R::RBX, R::RBP, R::R12, R::R13, R::R14, R::R15];
const MISSING: &str = "implicit File observer exact missing source response";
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
    PathValid,
    OpenReadonly,
    ReadInto,
    Close,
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
            Self::PathValid => (b"rable_file_path_valid\0", 1),
            Self::OpenReadonly => (b"rable_file_open_readonly\0", 1),
            Self::ReadInto => (b"rable_file_read_into\0", 3),
            Self::Close => (b"rable_file_close\0", 1),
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
    pub file_local: u16,
    pub packets: Vec<Packet>,
    pub calls: Vec<CallSite>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Replies {
    pub allocations: Vec<A>,
    pub path: Vec<u8>,
    pub open: Option<FileOpenPolicy>,
    pub read: Option<FileReadPolicy>,
    pub close: Option<FileClosePolicy>,
}
pub use super::implicit_byte_owner::{Buffer, StorageEvent};
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FilePhase {
    Initial,
    InProgress,
    Ready,
    Denied,
    Closed,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DescriptorState {
    pub phase: FilePhase,
    pub live: [bool; 3],
    pub open: Option<FileOpenObservation>,
    pub read: Option<FileReadObservation>,
    pub close: Option<FileClosePolicy>,
    pub events: Vec<DescriptorEvent>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FileState {
    pub token: Option<u64>,
    pub retired: bool,
    pub descriptors: DescriptorState,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Snapshot {
    pub words: Vec<Option<u64>>,
    pub mappings: Vec<Buffer>,
    pub file: FileState,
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
    pub flow: Flow,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Need {
    Allocation(u64),
    Open,
    Read,
    Close,
}
/// Actual decoded pre-syscall boundary of the one missing response.
/// These are virtual machine registers and model-validated pathname bytes,
/// not host file descriptors, mapping addresses or a performed syscall.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PendingSyscall {
    Mmap {
        address: u64,
        length: u64,
        protection: u64,
        flags: u64,
        descriptor: u64,
        offset: u64,
    },
    OpenAt {
        directory: u64,
        path: Vec<u8>,
        flags: u64,
        mode: u64,
    },
    Read {
        descriptor: u64,
        destination: u64,
        count: u64,
    },
    Close {
        descriptor: u64,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PendingObservation {
    pub packet: u16,
    pub need: Need,
    pub state: Snapshot,
    pub storage: Vec<StorageEvent>,
    pub calls: Vec<RuntimeCall>,
    pub pending_call: RuntimeCallEntry,
    pub syscall: PendingSyscall,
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
        file: DescriptorState,
    },
    Missing(Box<PendingObservation>),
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
    file_before: FileState,
}
struct Active {
    before: Snapshot,
    calls: Vec<RuntimeCall>,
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
    file_token: Option<u64>,
    file_retired: bool,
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
fn descriptor(cpu: &Cpu<'_>) -> ResultOf<DescriptorState> {
    cpu.file
        .as_ref()
        .ok_or("implicit File environment absent")?
        .implicit_state()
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
    fn file_state(&self, cpu: &Cpu<'_>) -> ResultOf<FileState> {
        Ok(FileState {
            token: self.file_token,
            retired: self.file_retired,
            descriptors: descriptor(cpu)?,
        })
    }
    fn replies_consumed(&self, cpu: &Cpu<'_>) -> ResultOf<bool> {
        let d = descriptor(cpu)?;
        Ok(mem(cpu)?.implicit_remaining()? == 0
            && d.open.is_some() == self.replies.open.is_some()
            && d.read.is_some() == self.replies.read.is_some()
            && d.close.is_some() == self.replies.close.is_some())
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
        let file = self.file_state(cpu)?;
        let want = if let Some(token) = file.token {
            Some(token)
        } else if file.retired {
            Some(0)
        } else {
            None
        };
        if words.get(usize::from(self.plan.file_local)) != Some(&want) {
            return err("implicit actual source File local/token differs");
        }
        Ok(Snapshot {
            words,
            mappings,
            file,
        })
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
        mem_mut(cpu)?.implicit_begin()?;
        self.active = Some(Active {
            before,
            calls: vec![],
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
            Runtime::PathValid => {
                let h = self.handle(a[0])?;
                let bytes = memory.implicit_snapshot(h.base, h.cap, h.len)?;
                let expected =
                    !bytes.is_empty() && !bytes.contains(&0) && std::str::from_utf8(&bytes).is_ok();
                if reply != u64::from(expected) {
                    return err("actual File application pathname predicate differs");
                }
            }
            Runtime::OpenReadonly => {
                if self.file_token.is_some()
                    || self.file_retired
                    || p.file_before.descriptors.phase != FilePhase::Initial
                {
                    return err("actual File open not fresh");
                }
                let h = self.handle(a[0])?;
                let bytes = memory.implicit_snapshot(h.base, h.cap, h.len)?;
                let d = descriptor(cpu)?;
                if bytes.is_empty() || bytes.contains(&0) {
                    if reply != 3 || d != p.file_before.descriptors {
                        return err("actual invalid raw pathname host activity differs");
                    }
                } else {
                    let observed = d
                        .open
                        .as_ref()
                        .ok_or("actual File open observation absent")?;
                    if observed.path != bytes || bytes != self.replies.path {
                        return err("actual raw pathname differs");
                    }
                    match observed.outcome {
                        FileOpenOutcome::Opened => {
                            if self.replies.open != Some(FileOpenPolicy::Opened)
                                || reply <= 1u64 << 63
                                || d.phase != FilePhase::Ready
                                || d.live != [false, false, true]
                            {
                                return err("actual opened File token or descriptor differs");
                            }
                            self.file_token = Some(reply);
                        }
                        FileOpenOutcome::Denied(stage) => {
                            if self.replies.open != Some(FileOpenPolicy::Deny(stage))
                                || reply != 1
                                || d.phase != FilePhase::Denied
                                || d.live != [false; 3]
                            {
                                return err("actual denied File descriptor cleanup differs");
                            }
                        }
                    }
                }
            }
            Runtime::ReadInto => {
                if self.file_token != Some(a[0])
                    || a[2] != 1
                    || p.file_before.descriptors.phase != FilePhase::Ready
                    || p.file_before.descriptors.read.is_some()
                {
                    return err("actual File read token/request differs");
                }
                let mut h = self.handle(a[1])?;
                let d = descriptor(cpu)?;
                let r = d
                    .read
                    .as_ref()
                    .ok_or("actual File read observation absent")?;
                if r.offset != h.len as u64
                    || r.requested != 1
                    || self.replies.read != Some(r.response)
                    || d.phase != FilePhase::Ready
                    || d.live != [false, false, true]
                    || d.events != p.file_before.descriptors.events
                {
                    return err("actual File read mapping/descriptor differs");
                }
                match r.response {
                    FileReadPolicy::Data(byte) => {
                        if reply != 1
                            || r.actual != 1
                            || h.len as u64 >= h.cap
                            || events
                                != [StorageEvent::Write {
                                    base: h.base,
                                    offset: h.len as u64,
                                    byte,
                                }]
                        {
                            return err("actual File transfer write/count differs");
                        }
                        h.len += 1;
                        self.handles.insert(a[1], h);
                    }
                    FileReadPolicy::Eof | FileReadPolicy::Error => {
                        let expected = if r.response == FileReadPolicy::Eof {
                            0
                        } else {
                            (-10i64) as u64
                        };
                        if reply != expected || r.actual != 0 || !events.is_empty() {
                            return err("actual File EOF/error wrote data or wrong reply");
                        }
                    }
                }
                if memory.implicit_snapshot(h.base, h.cap, h.len)? != r.prefix_after {
                    return err("actual File initialized byte prefix differs");
                }
            }
            Runtime::Close => {
                if self.file_token != Some(a[0])
                    || p.file_before.descriptors.phase != FilePhase::Ready
                {
                    return err("actual File close token differs");
                }
                let d = descriptor(cpu)?;
                let close = d.close.ok_or("actual File close observation absent")?;
                let expected = if close == FileClosePolicy::Closed {
                    0
                } else {
                    (-10i64) as u64
                };
                if self.replies.close != Some(close)
                    || reply != expected
                    || d.phase != FilePhase::Closed
                    || d.live != [false; 3]
                    || !events.is_empty()
                {
                    return err("actual File close result or retirement differs");
                }
                self.file_token = None;
                self.file_retired = true;
            }
        }
        if !matches!(
            p.entry.runtime,
            Runtime::OpenReadonly | Runtime::ReadInto | Runtime::Close
        ) && self.file_state(cpu)? != p.file_before
        {
            return err("byte/path predicate runtime modified actual File state");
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
        syscall: PendingSyscall,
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
        if !self.replies_consumed(cpu)? {
            return err("implicit File unused responses at missing boundary");
        }
        self.missing = Some(PendingObservation {
            packet: current.id,
            need,
            state,
            storage,
            calls: active.calls.clone(),
            pending_call: p.entry.clone(),
            syscall,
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
                    return self.missing_response(
                        cpu,
                        Need::Allocation(len),
                        PendingSyscall::Mmap {
                            address: cpu.reg(R::RDI)?,
                            length: len,
                            protection: cpu.reg(R::RDX)?,
                            flags: cpu.reg(R::R10)?,
                            descriptor: cpu.reg(R::R8)?,
                            offset: cpu.reg(R::R9)?,
                        },
                    );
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
            257 | 332 | 138 | 3 | 0 => {
                let f = cpu
                    .file
                    .as_ref()
                    .ok_or("implicit File environment absent")?;
                let fd = cpu.reg(R::RDI)?;
                match pending.entry.runtime {
                    Runtime::OpenReadonly if matches!(n, 257 | 332 | 138 | 3) => {
                        if self.replies.open.is_none() {
                            if n != 257 {
                                return err("missing File open was not first probe");
                            }
                            let (max, stack) = f.pathname_limit(fd)?;
                            let path = cpu.file_c_string(cpu.reg(R::RSI)?, max, stack)?;
                            f.implicit_missing_open(fd, &path, cpu.reg(R::RDX)?, cpu.reg(R::R10)?)?;
                            let h = self.handle(pending.entry.args[0])?;
                            if path != mem(cpu)?.implicit_snapshot(h.base, h.cap, h.len)? {
                                return err("missing File raw path differs from owner bytes");
                            }
                            return self.missing_response(
                                cpu,
                                Need::Open,
                                PendingSyscall::OpenAt {
                                    directory: fd,
                                    path,
                                    flags: cpu.reg(R::RDX)?,
                                    mode: cpu.reg(R::R10)?,
                                },
                            );
                        }
                    }
                    Runtime::ReadInto if n == 0 => {
                        f.implicit_readable(fd)?;
                        let h = self.handle(pending.entry.args[1])?;
                        let address = h
                            .base
                            .checked_add(h.len as u64)
                            .ok_or("File destination address overflow")?;
                        if cpu.reg(R::RSI)? != address
                            || cpu.reg(R::RDX)? != 1
                            || h.len as u64 >= h.cap
                            || self.file_token != Some(pending.entry.args[0])
                        {
                            return err("actual File raw read destination/lease differs");
                        }
                        if self.replies.read.is_none() {
                            return self.missing_response(
                                cpu,
                                Need::Read,
                                PendingSyscall::Read {
                                    descriptor: fd,
                                    destination: cpu.reg(R::RSI)?,
                                    count: cpu.reg(R::RDX)?,
                                },
                            );
                        }
                    }
                    Runtime::Close if n == 3 => {
                        f.implicit_readable(fd)?;
                        if self.file_token != Some(pending.entry.args[0]) {
                            return err("actual File raw close token differs");
                        }
                        if self.replies.close.is_none() {
                            return self.missing_response(
                                cpu,
                                Need::Close,
                                PendingSyscall::Close { descriptor: fd },
                            );
                        }
                    }
                    _ => {
                        return err("raw file syscall outside exact active File-runtime operation");
                    }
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
                    file_before: self.file_state(cpu)?,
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
        if !self.replies_consumed(cpu)?
            || self.file_token.is_some()
            || descriptor(cpu)?.live != [false; 3]
        {
            return err("implicit File ordinary exit has live or unused descriptor responses");
        }
        Ok(())
    }
}
/// Observe only fixed original implicit owner images, relative compiler-owned
/// packet/call catalog, and the explicit short independent response prefix.
#[doc(hidden)]
pub fn model_implicit_file_owner(
    bytes: &[u8],
    fuel: u64,
    plan: Plan,
    replies: Replies,
) -> ResultOf<Observation> {
    if !matches!(replies.path.as_slice(), b"a" | [255]) {
        return err("implicit private model fixed envelope exceeds bound");
    }
    model_implicit_file_owner_inner(bytes, fuel, plan, replies)
}

/// An abstract basename role from the original source trace, or an exact
/// history which stops/returns before that role is reached. Never a path
/// supplied to the host filesystem or a runtime capability.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceReplies {
    pub allocations: Vec<A>,
    pub basename: Option<Vec<u8>>,
    pub open: Option<FileOpenPolicy>,
    pub read: Option<FileReadPolicy>,
    pub close: Option<FileClosePolicy>,
}

fn abstract_basename(bytes: &[u8]) -> bool {
    (1..=64).contains(&bytes.len())
        && !bytes.contains(&0)
        && !bytes.contains(&b'/')
        && !bytes.contains(&b'\\')
        && bytes != b"."
        && bytes != b".."
}

/// Distinct bounded source-derived observer entry. The original fixed
/// b"a"/[255] model entry above retains its exact whitelist.
#[doc(hidden)]
pub fn model_implicit_file_owner_source(
    bytes: &[u8],
    fuel: u64,
    plan: Plan,
    replies: SourceReplies,
) -> ResultOf<Observation> {
    if replies
        .basename
        .as_ref()
        .is_some_and(|p| !abstract_basename(p))
        || (replies.basename.is_none()
            && (replies.open.is_some() || replies.read.is_some() || replies.close.is_some()))
    {
        return err("source File basename role outside original bounded model");
    }
    // Empty is unreachable for the absent role: the exact abstract initial
    // open policy rejects every real nonempty probe, and no open response
    // is supplied. The caller also compares exact source calls and events.
    model_implicit_file_owner_inner(
        bytes,
        fuel,
        plan,
        Replies {
            allocations: replies.allocations,
            path: replies.basename.unwrap_or_default(),
            open: replies.open,
            read: replies.read,
            close: replies.close,
        },
    )
}

fn model_implicit_file_owner_inner(
    bytes: &[u8],
    fuel: u64,
    plan: Plan,
    replies: Replies,
) -> ResultOf<Observation> {
    if bytes.len() > 16 * 1024 * 1024
        || fuel > 5_000_000
        || replies.allocations.len() > 4
        || plan.locals > 256
        || plan.file_local >= plan.locals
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
    // Missing choices are inaccessible placeholders: every absent source
    // response stops at its actual validated raw syscall before consumption.
    let file = Some(file_io::Environment::new(FilePolicy {
        path: &replies.path,
        open: replies
            .open
            .unwrap_or(FileOpenPolicy::Deny(file_io::OpenFailure::ProbeOpen)),
        read: replies.read,
        close: replies.close.unwrap_or(FileClosePolicy::Error),
        allow_mmap_at_most: 0,
    })?);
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
        file_token: None,
        file_retired: false,
        active: None,
        pending: None,
        events: vec![],
        returned: None,
        missing: None,
    };
    let result = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new_implicit_file_owner(
            &replies.allocations,
        )?),
        None,
        None,
        None,
        file,
        Some(CallWatch::ImplicitFileOwner(&mut watch)),
    );
    let completion = match result {
        Ok((elf, _, _, _, file)) => {
            if watch.missing.is_some() {
                return err("implicit File missing response became normal return");
            }
            Completion::Returned {
                elf,
                file: file
                    .ok_or("implicit File policy absent")?
                    .implicit_state()?,
            }
        }
        Err(why) if why == MISSING => Completion::Missing(Box::new(
            watch
                .missing
                .take()
                .ok_or("implicit exact missing record absent")?,
        )),
        Err(why) => return Err(why),
    };
    Ok(Observation {
        events: watch.events,
        completion,
    })
}

#[cfg(test)]
mod source_path_tests {
    use super::*;
    #[test]
    fn bounded_abstract_basename_does_not_change_fixed_path_entry() {
        for raw in [b"z9".as_slice(), b"rec", &[255], &[b'x'; 64]] {
            assert!(abstract_basename(raw));
        }
        for raw in [
            b"".as_slice(),
            b".",
            b"..",
            b"a/b",
            b"a\\b",
            b"a\0b",
            &[b'x'; 65],
        ] {
            assert!(!abstract_basename(raw));
        }
        let plan = Plan {
            frame_bytes: 96,
            locals: 9,
            file_local: 0,
            packets: vec![],
            calls: vec![],
        };
        let fixed = Replies {
            allocations: vec![],
            path: b"z9".to_vec(),
            open: None,
            read: None,
            close: None,
        };
        assert_eq!(
            model_implicit_file_owner(&[], 0, plan.clone(), fixed).unwrap_err(),
            "implicit private model fixed envelope exceeds bound"
        );
        let source = SourceReplies {
            allocations: vec![],
            basename: None,
            open: Some(FileOpenPolicy::Opened),
            read: None,
            close: None,
        };
        assert_eq!(
            model_implicit_file_owner_source(&[], 0, plan, source).unwrap_err(),
            "source File basename role outside original bounded model"
        );
    }
}
