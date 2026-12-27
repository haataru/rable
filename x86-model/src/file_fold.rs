//! Opt-in decoded observation of the bounded file-fold fixture. Uses the
//! original file environment's threshold policy, not an arbitrary allocator.
//! No host launch, pathname selection or new syscall/instruction admission.
use super::closed_stream_fixture::fixed_fixture_symbols;
use super::file_fold_scratch::{Phase, Scratch, Window};
use super::{
    CallWatch, Cpu, ElfFileValidatorObservation, FileClosePolicy, FileOpenOutcome,
    FileValidatorPolicy, FileValidatorReadRole, FileValidatorResponseKind, Instruction, K, M, R,
    StreamFixtureScalar, byte_memory, err, file_io, model_observed,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FileFoldFrame {
    pub frame_size: u32,
    pub slot_offset: u32,
    pub state_types: Vec<StreamFixtureScalar>,
    pub read_site: Option<u32>,
    pub init_site: u32,
    pub step_site: Option<u32>,
    pub finish_site: u32,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FileFoldStep {
    pub offset: usize,
    pub lo: u64,
    pub hi: u64,
    pub used: u64,
    pub before: Vec<u64>,
    pub after: Vec<u64>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FileFoldObservation {
    pub file: ElfFileValidatorObservation,
    pub snapshot: Vec<u8>,
    pub initial: Option<Vec<u64>>,
    pub steps: Vec<FileFoldStep>,
    pub final_state: Option<Vec<u64>>,
    pub value: Option<u8>,
}
type Range = (u64, u64);
const ENOMEM: u64 = (-12i64) as u64;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Role {
    Path = 0,
    Main = 1,
    Probe = 2,
}
fn role(n: u64, index: usize) -> Option<Role> {
    match (n, index) {
        (_, 0) => Some(Role::Path),
        (0, 1) => Some(Role::Probe),
        (_, 1) => Some(Role::Main),
        (1..=4096, 2) => Some(Role::Probe),
        _ => None,
    }
}
impl Role {
    fn size(self, n: u64) -> u64 {
        match self {
            Self::Path => 9,
            Self::Main => n,
            Self::Probe => 1,
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Callee {
    New(Role),
    Release(Role),
    Read,
    Init,
    Step,
    Finish,
}
#[derive(Clone, Copy)]
struct Pending {
    role: Callee,
    ip: u64,
    sp: u64,
}
#[derive(Clone, Copy)]
struct Owner {
    handle: u64,
    base: u64,
}
struct Symbols {
    main: Range,
    init: Range,
    step: Range,
    finish: Range,
    new: Range,
    release: Range,
    read: Option<Range>,
}
impl Symbols {
    fn new(bytes: &[u8], read: bool) -> Result<Self, String> {
        let [main, init, step, finish, new, release] = fixed_fixture_symbols(
            bytes,
            [
                (b"rable_main\0" as &[u8], 0x12),
                (b"rable_fn_0\0", 2),
                (b"rable_fn_1\0", 2),
                (b"rable_fn_2\0", 2),
                (b"rable_buffer_new\0", 0x12),
                (b"rable_buffer_release\0", 0x12),
            ],
        )?;
        let read = if read {
            Some(fixed_fixture_symbols(bytes, [(b"rable_buffer_read\0" as &[u8], 0x12)])?[0])
        } else {
            None
        };
        let mut ranges = vec![main, init, step, finish, new, release];
        ranges.extend(read);
        ranges.sort_unstable();
        if ranges.windows(2).any(|p| p[0].1 > p[1].0) {
            return err("overlapping fold symbols");
        }
        Ok(Self {
            main,
            init,
            step,
            finish,
            new,
            release,
            read,
        })
    }
}
pub(super) struct Watch {
    sym: Symbols,
    d: FileFoldFrame,
    n: u64,
    threshold: u64,
    scratch: Scratch,
    root: Option<(u64, u64)>,
    ret: Option<u64>,
    pending: Option<Pending>,
    owners: [Option<Owner>; 3],
    reserves: usize,
    denied: bool,
    map_reply: Option<u64>,
    unmapped: bool,
    initial: Option<Vec<u64>>,
    steps: Vec<FileFoldStep>,
    final_state: Option<Vec<u64>>,
    value: Option<u8>,
    progress: usize,
    pending_step: Option<FileFoldStep>,
}
impl Watch {
    fn new(sym: Symbols, d: FileFoldFrame, n: u64, threshold: u64) -> Result<Self, String> {
        let scratch = Scratch::new(n.try_into().map_err(|_| "fold bound")?, d.state_types.len())?;
        if !d.frame_size.is_multiple_of(16)
            || d.frame_size > 8192
            || !d.slot_offset.is_multiple_of(8)
            || d.slot_offset as usize + scratch.slot_len() > d.frame_size as usize
            || d.read_site.is_some() != (n != 0)
            || d.step_site.is_some() != (n != 0)
        {
            return err("invalid file fold frame layout");
        }
        let mut sites = vec![d.init_site, d.finish_site];
        sites.extend(d.read_site);
        sites.extend(d.step_site);
        sites.sort_unstable();
        if sites
            .windows(2)
            .any(|p| u64::from(p[0]) + 5 > u64::from(p[1]))
            || sites
                .iter()
                .any(|&x| u64::from(x) + 5 > sym.main.1 - sym.main.0)
        {
            return err("invalid file fold call sites");
        }
        Ok(Self {
            sym,
            d,
            n,
            threshold,
            scratch,
            root: None,
            ret: None,
            pending: None,
            owners: [None; 3],
            reserves: 0,
            denied: false,
            map_reply: None,
            unmapped: false,
            initial: None,
            steps: vec![],
            final_state: None,
            value: None,
            progress: 0,
            pending_step: None,
        })
    }
    pub(super) fn entry(&self) -> u64 {
        self.sym.init.0
    }
    fn main(&self, ip: u64) -> bool {
        (self.sym.main.0..self.sym.main.1).contains(&ip)
    }
    fn file<'a, 'b>(&self, cpu: &'a Cpu<'b>) -> Result<&'a file_io::Environment<'b>, String> {
        cpu.file
            .as_ref()
            .ok_or_else(|| "missing fold file environment".into())
    }
    fn ready<'a, 'b>(&self, cpu: &'a Cpu<'b>, empty: bool) -> Result<&'a [u8], String> {
        let f = self.file(cpu)?;
        let (prefix, terminal, reads) = f.validator_progress()?;
        if !terminal
            || f.close != Some(FileClosePolicy::Closed)
            || !f
                .open
                .as_ref()
                .is_some_and(|o| o.outcome == FileOpenOutcome::Opened && o.path == b"input.txt")
            || reads
                .last()
                .is_none_or(|r| r.response != FileValidatorResponseKind::Eof)
            || self.denied
            || self.owners[Role::Path as usize].is_some()
            || self.owners[Role::Probe as usize].is_some()
            || (empty
                && (self.owners.iter().any(Option::is_some)
                    || cpu
                        .memory
                        .as_ref()
                        .is_none_or(byte_memory::Memory::has_live_maps)))
        {
            return err("fold requires successful terminal read, close and exact cleanup");
        }
        Ok(prefix)
    }
    fn args(cpu: &Cpu<'_>, n: usize) -> Result<Vec<u64>, String> {
        let regs = [R::RDI, R::RSI, R::RDX, R::RCX, R::R8, R::R9];
        let sp = cpu.reg(R::RSP)?;
        (0..n)
            .map(|k| {
                if let Some(&r) = regs.get(k) {
                    cpu.reg(r)
                } else {
                    cpu.mem(
                        sp.checked_add((k - 5) as u64 * 8)
                            .ok_or("fold outgoing words")?,
                        8,
                    )
                }
            })
            .collect()
    }
    fn check_site(&self, i: &Instruction, site: Option<u32>, target: u64) -> Result<(), String> {
        if site.map(|s| self.sym.main.0 + u64::from(s)) != Some(i.ip())
            || i.mnemonic() != M::Call
            || i.op0_kind() != K::NearBranch64
            || i.near_branch64() != target
        {
            return err("fold call is not the captured direct relocation");
        }
        Ok(())
    }
    fn caller(&self, cpu: &Cpu<'_>, i: &Instruction) -> Result<Pending, String> {
        if self.pending.is_some()
            || self.root.is_none()
            || !self.main(i.ip())
            || i.mnemonic() != M::Call
            || cpu.mem(cpu.reg(R::RSP)?, 8)? != i.next_ip()
        {
            return err("fold helper not directly called by active main");
        }
        let window = cpu
            .file_fold_window
            .as_ref()
            .ok_or("missing private fold frame")?;
        let root_sp = self.root.ok_or("missing fold main")?.1;
        let rbp = cpu.reg(R::RBP)?;
        // At entry into a directly called helper RSP includes the just-pushed
        // return address; any stack-passed argument belongs below the slot.
        if rbp.checked_add(8) != Some(root_sp)
            || cpu
                .reg(R::RSP)?
                .checked_add(8)
                .is_none_or(|x| x > window.base)
            || window
                .base
                .checked_add(window.size as u64)
                .is_none_or(|end| end > rbp)
        {
            return err("fold slot not wholly in actual main frame");
        }
        Ok(Pending {
            role: Callee::Init,
            ip: i.next_ip(),
            sp: cpu.reg(R::RSP)?,
        })
    }
    fn arg_state(&self, actual: &[u64]) -> bool {
        actual == self.scratch.last
            && self
                .d
                .state_types
                .iter()
                .zip(actual)
                .all(|(&t, &v)| t.canonical(v))
    }
    fn canonical(&self, v: &[u64]) -> bool {
        v.len() == self.d.state_types.len()
            && self
                .d
                .state_types
                .iter()
                .zip(v)
                .all(|(&t, &v)| t.canonical(v))
    }
    fn start(&mut self, cpu: &mut Cpu<'_>, i: &Instruction, c: Callee) -> Result<(), String> {
        let mut p = self.caller(cpu, i)?;
        p.role = c;
        match c {
            Callee::New(role_) => {
                let f = self.file(cpu)?;
                if self.scratch.phase != Phase::Acquisition
                    || self.denied
                    || self.map_reply.is_some()
                    || cpu.reg(R::RDI)? != role_.size(self.n)
                    || (role_ == Role::Path && f.open.is_some())
                    || (role_ != Role::Path
                        && (!f
                            .open
                            .as_ref()
                            .is_some_and(|o| o.outcome == FileOpenOutcome::Opened)
                            || self.owners[0].is_some()
                            || f.close.is_some()))
                {
                    return err("fold reserve occurs outside expected phase");
                }
                self.reserves += 1;
            }
            Callee::Release(r) => {
                let owner = self.owners[r as usize].ok_or("fold releasing absent owner")?;
                let f = self.file(cpu)?;
                if self.scratch.phase != Phase::Acquisition
                    || self.unmapped
                    || owner.handle != cpu.reg(R::RDI)?
                    || (r == Role::Path && f.open.is_none())
                    || (r != Role::Path && f.close.is_none())
                    || (r == Role::Main && self.owners[2].is_some())
                {
                    return err("fold release order differs");
                }
                if r == Role::Main && f.close == Some(FileClosePolicy::Closed) {
                    let (prefix, _, reads) = f.validator_progress()?;
                    if reads
                        .last()
                        .is_some_and(|r| r.response == FileValidatorResponseKind::Eof)
                        && self.scratch.snapshot != prefix
                    {
                        return err("fold main released before exact initialized snapshot");
                    }
                }
            }
            Callee::Read => {
                self.check_site(
                    i,
                    self.d.read_site,
                    self.sym.read.ok_or("unexpected fold read")?.0,
                )?;
                let k = self.scratch.snapshot.len();
                let byte = *self
                    .ready(cpu, false)?
                    .get(k)
                    .ok_or("fold snapshot read outside active extent")?;
                let owner = self.owners[1].ok_or("fold snapshot read lacks main owner")?;
                if self.scratch.phase != Phase::Acquisition
                    || self.scratch.checked.is_some()
                    || cpu.reg(R::RDI)? != owner.handle
                    || cpu.reg(R::RSI)? != k as u64
                {
                    return err("fold READ handle or index differs");
                }
                cpu.file_fold_window
                    .as_ref()
                    .ok_or("missing fold window")?
                    .probe
                    .set(Some((owner.base, owner.base + k as u64, byte, false)));
            }
            Callee::Init | Callee::Step | Callee::Finish => {
                if self.ready(cpu, true)? != self.scratch.snapshot || self.scratch.checked.is_some()
                {
                    return err("fold callback before complete snapshot");
                }
                let base = cpu
                    .file_fold_window
                    .as_ref()
                    .ok_or("missing fold scratch")?
                    .base;
                let w = self.d.state_types.len();
                let count = match c {
                    Callee::Init => 1,
                    Callee::Step => w + 4,
                    Callee::Finish => w,
                    _ => unreachable!(),
                };
                if cpu
                    .reg(R::RSP)?
                    .checked_add(8 + count.saturating_sub(6) as u64 * 8)
                    .is_none_or(|top| top > base)
                {
                    return err("fold outgoing ABI overlaps private snapshot");
                }
                match c {
                    Callee::Init => {
                        self.check_site(i, Some(self.d.init_site), self.sym.init.0)?;
                        if self.initial.is_some()
                            || self.scratch.phase != Phase::Acquisition
                            || cpu.reg(R::RDI)? != base + self.scratch.committed_offset() as u64
                        {
                            return err("fold init slot/chronology differs");
                        }
                        self.scratch.phase = Phase::Init;
                    }
                    Callee::Step => {
                        self.check_site(i, self.d.step_site, self.sym.step.0)?;
                        self.scratch.prepare()?;
                        let args = Self::args(cpu, w + 4)?;
                        let chunk = self
                            .scratch
                            .snapshot
                            .get(self.progress..)
                            .ok_or("fold progress")?;
                        let used = chunk.len().min(16);
                        let mut packed = [0; 16];
                        packed[..used].copy_from_slice(&chunk[..used]);
                        let lo = u64::from_le_bytes(packed[..8].try_into().unwrap());
                        let hi = u64::from_le_bytes(packed[8..].try_into().unwrap());
                        if self.scratch.phase != Phase::Between
                            || used == 0
                            || self.scratch.read != self.progress + used
                            || args[0] != base + self.scratch.proposal_offset() as u64
                            || !self.arg_state(&args[1..w + 1])
                            || args[w + 1..] != [lo, hi, used as u64]
                        {
                            return err(
                                "fold step arguments differ from committed state or exact consumed chunk",
                            );
                        }
                        self.pending_step = Some(FileFoldStep {
                            offset: self.progress,
                            before: self.scratch.last.clone(),
                            lo,
                            hi,
                            used: used as u64,
                            after: vec![],
                        });
                        self.scratch.phase = Phase::Step;
                    }
                    Callee::Finish => {
                        self.check_site(i, Some(self.d.finish_site), self.sym.finish.0)?;
                        self.scratch.prepare()?;
                        if self.scratch.phase != Phase::Between
                            || self.progress != self.scratch.snapshot.len()
                            || self.scratch.read != self.progress
                            || !self.arg_state(&Self::args(cpu, w)?)
                        {
                            return err("fold finish bypasses chunks or receives wrong state");
                        }
                        self.final_state = Some(self.scratch.last.clone());
                        self.scratch.phase = Phase::Finish;
                    }
                    _ => unreachable!(),
                }
            }
        }
        self.pending = Some(p);
        Ok(())
    }
    fn returned(&mut self, cpu: &Cpu<'_>, i: &Instruction, p: Pending) -> Result<(), String> {
        if i.mnemonic() != M::Ret || cpu.reg(R::RSP)? != p.sp + 8 {
            return err("fold helper did not return to exact caller");
        }
        let result = cpu.reg(R::RAX)?;
        match p.role {
            Callee::New(r) => {
                let map = self
                    .map_reply
                    .take()
                    .ok_or("fold reserve did not perform mmap")?;
                if map == ENOMEM {
                    if result != (-7i64 as u64) {
                        return err("fold reserve denial result differs");
                    }
                    self.denied = true;
                } else {
                    if result == 0
                        || result > i64::MAX as u64
                        || self
                            .owners
                            .iter()
                            .flatten()
                            .any(|o| o.handle == result || o.base == map)
                    {
                        return err("fold reserve reused owner or mapping");
                    }
                    self.owners[r as usize] = Some(Owner {
                        handle: result,
                        base: map,
                    });
                }
            }
            Callee::Release(r) => {
                if !self.unmapped || result != 0 {
                    return err("fold release did not unmap exactly once");
                }
                self.unmapped = false;
                self.owners[r as usize] = None;
                let window = cpu.file_fold_window.as_ref().ok_or("missing fold frame")?;
                if r == Role::Probe
                    && self.file(cpu)?.close == Some(FileClosePolicy::Closed)
                    && self
                        .file(cpu)?
                        .validator_progress()?
                        .2
                        .last()
                        .is_some_and(|last| last.response == FileValidatorResponseKind::Eof)
                    && let Some(main) = self.owners[Role::Main as usize]
                {
                    window.protected.set(Some((main.base, self.n)));
                } else if r == Role::Main {
                    window.protected.set(None);
                }
            }
            Callee::Read => {
                let (_, _, byte, seen) = cpu
                    .file_fold_window
                    .as_ref()
                    .and_then(|w| w.probe.take())
                    .ok_or("fold READ missing address observation")?;
                if !seen || result != u64::from(byte) {
                    return err("fold READ did not load and return actual initialized file byte");
                }
                self.scratch.checked = Some(byte);
            }
            Callee::Init | Callee::Step => {
                if result != 0 {
                    return err("fold aggregate return sentinel differs");
                }
                let state = self.scratch.result(p.role == Callee::Init)?;
                if !self.canonical(&state) {
                    return err("fold aggregate contains noncanonical state");
                }
                if p.role == Callee::Init {
                    self.initial = Some(state);
                } else {
                    let mut step = self
                        .pending_step
                        .take()
                        .ok_or("fold step history missing")?;
                    self.progress += step.used as usize;
                    step.after = state;
                    self.steps.push(step);
                }
            }
            Callee::Finish => {
                if result > 127 {
                    return err("fold returned non-application status");
                }
                self.value = Some(result as u8);
                self.scratch.phase = Phase::Done;
            }
        }
        self.pending = None;
        Ok(())
    }
    pub(super) fn before(&self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if let Some(p) = self.pending
            && self.main(i.ip())
        {
            return err(&format!("fold caller resumed with pending {:?}", p.role));
        }
        if i.mnemonic() != M::Syscall {
            return Ok(());
        }
        let number = cpu.reg(R::RAX)?;
        if number == 60 {
            return if self.ret.is_some() && self.pending.is_none() {
                Ok(())
            } else {
                err("early file fold exit")
            };
        }
        if self.root.is_none() || self.ret.is_some() || self.scratch.phase != Phase::Acquisition {
            return err("file fold effect outside acquisition");
        }
        let f = self.file(cpu)?;
        match number {
            9 => match self.pending.map(|p| p.role) {
                Some(Callee::New(r))
                    if self.map_reply.is_none() && cpu.reg(R::RSI)? == r.size(self.n) =>
                {
                    Ok(())
                }
                _ => err("file fold unexpected mmap"),
            },
            11 => match self.pending.map(|p| p.role) {
                Some(Callee::Release(r)) => {
                    let o = self.owners[r as usize].ok_or("fold unmap owner")?;
                    if self.unmapped
                        || o.base != cpu.reg(R::RDI)?
                        || cpu.reg(R::RSI)? != r.size(self.n)
                    {
                        return err("file fold unexpected unmap");
                    }
                    let (prefix, _, reads) = f.validator_progress()?;
                    let expected = match r {
                        Role::Path => &b"input.txt"[..],
                        Role::Main => prefix,
                        Role::Probe => reads
                            .iter()
                            .find(|r| r.role == FileValidatorReadRole::Probe)
                            .map_or(&[][..], |r| r.prefix_after.as_slice()),
                    };
                    let mut data = vec![0; expected.len()];
                    if !cpu
                        .memory
                        .as_ref()
                        .ok_or("fold memory")?
                        .read(o.base, &mut data)
                        || data != expected
                    {
                        return err("fold released mapping has wrong contents");
                    }
                    Ok(())
                }
                _ => err("file fold unexpected munmap"),
            },
            0 => {
                let (prefix, terminal, _) = f.validator_progress()?;
                let used = prefix.len() as u64;
                let (r, offset, want) = if used < self.n {
                    (Role::Main, used, self.n - used)
                } else {
                    (Role::Probe, 0, 1)
                };
                if self.pending.is_some()
                    || terminal
                    || self.denied
                    || self.owners[2].is_none()
                    || self.owners[r as usize].and_then(|o| o.base.checked_add(offset))
                        != Some(cpu.reg(R::RSI)?)
                    || want != cpu.reg(R::RDX)?
                {
                    return err("fold read not from exact live destination");
                }
                Ok(())
            }
            3 | 138 | 257 | 332 if self.pending.is_none() => {
                if f.validator_open_phase() != file_io::ValidatorOpenPhase::Completed {
                    let path =
                        self.owners[Role::Path as usize].ok_or("fold open lacks path owner")?;
                    let mut actual = [0; 9];
                    if self.reserves != 1
                        || !cpu
                            .memory
                            .as_ref()
                            .ok_or("missing fold memory")?
                            .read(path.base, &mut actual)
                        || actual != *b"input.txt"
                    {
                        return err("fold path allocation differs from fixed initialized bytes");
                    }
                }
                Ok(())
            }
            _ => err("unexpected effect in file fold"),
        }
    }
    pub(super) fn accesses(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if let Some(w) = &cpu.file_fold_window {
            let main = self.main(i.ip());
            for a in w.take() {
                self.scratch.consume(a, main)?;
            }
        }
        Ok(())
    }
    pub(super) fn entered(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if i.mnemonic() == M::Syscall {
            match self.pending.map(|p| p.role) {
                Some(Callee::New(r)) => {
                    let base = cpu.reg(R::RAX)?;
                    if (r.size(self.n) > self.threshold) != (base == ENOMEM) {
                        return err("fold allocation differs from threshold");
                    }
                    self.map_reply = Some(base);
                }
                Some(Callee::Release(_)) => {
                    if cpu.reg(R::RAX)? != 0 {
                        return err("fold unmap failed");
                    }
                    self.unmapped = true;
                }
                _ => {}
            }
        }
        if cpu.ip == self.sym.main.0 {
            if self.root.is_some()
                || self.ret.is_some()
                || i.mnemonic() != M::Call
                || i.ip() != cpu.image.entry
                || i.op0_kind() != K::NearBranch64
                || i.near_branch64() != cpu.ip
            {
                return err("fold main not entered once from process entry");
            }
            let sp = cpu.reg(R::RSP)?;
            if sp + 8 != super::STACK_TOP || cpu.mem(sp, 8)? != i.next_ip() {
                return err("fold main return frame differs");
            }
            let base = sp
                .checked_sub(8 + u64::from(self.d.frame_size))
                .and_then(|x| x.checked_add(u64::from(self.d.slot_offset)))
                .ok_or("fold frame extent")?;
            cpu.file_fold_window = Some(Window::new(base, self.scratch.slot_len())?);
            self.root = Some((i.next_ip(), sp));
            return Ok(());
        }
        if let Some((ip, sp)) = self.root
            && ip == cpu.ip
        {
            if i.mnemonic() != M::Ret
                || !self.main(i.ip())
                || cpu.reg(R::RSP)? != sp + 8
                || self.pending.is_some()
                || self.ret.is_some()
            {
                return err("fold main return differs");
            }
            self.ret = Some(cpu.reg(R::RAX)?);
            cpu.file_fold_window = None;
            return Ok(());
        }
        if let Some(p) = self.pending
            && cpu.ip == p.ip
        {
            return self.returned(cpu, i, p);
        }
        let c = if cpu.ip == self.sym.init.0 {
            Some(Callee::Init)
        } else if cpu.ip == self.sym.step.0 {
            Some(Callee::Step)
        } else if cpu.ip == self.sym.finish.0 {
            Some(Callee::Finish)
        } else if self.sym.read.is_some_and(|r| r.0 == cpu.ip) {
            Some(Callee::Read)
        } else if cpu.ip == self.sym.new.0 {
            Some(Callee::New(
                role(self.n, self.reserves).ok_or("extra fold reserve")?,
            ))
        } else if cpu.ip == self.sym.release.0 {
            let h = cpu.reg(R::RDI)?;
            let r = [Role::Path, Role::Main, Role::Probe]
                .into_iter()
                .find(|&r| self.owners[r as usize].is_some_and(|o| o.handle == h))
                .ok_or("unknown released fold owner")?;
            Some(Callee::Release(r))
        } else {
            None
        };
        if let Some(c) = c {
            return self.start(cpu, i, c);
        }
        for (range, ok) in [
            (
                Some(self.sym.new),
                matches!(
                    self.pending,
                    Some(Pending {
                        role: Callee::New(_),
                        ..
                    })
                ),
            ),
            (
                Some(self.sym.release),
                matches!(
                    self.pending,
                    Some(Pending {
                        role: Callee::Release(_),
                        ..
                    })
                ),
            ),
            (
                self.sym.read,
                matches!(
                    self.pending,
                    Some(Pending {
                        role: Callee::Read,
                        ..
                    })
                ),
            ),
        ] {
            if range.is_some_and(|(lo, hi)| (lo..hi).contains(&cpu.ip)) && !ok {
                return err("untracked file fold runtime entry");
            }
        }
        for (range, ok) in [
            (self.sym.init, Some(Callee::Init)),
            (self.sym.step, Some(Callee::Step)),
            (self.sym.finish, Some(Callee::Finish)),
        ] {
            if (range.0..range.1).contains(&cpu.ip) && self.pending.map(|p| p.role) != ok {
                return err("untracked entry into file fold callback");
            }
        }
        Ok(())
    }
    pub(super) fn finish(&self, cpu: &Cpu<'_>, exit: u64) -> Result<(), String> {
        let f = self.file(cpu)?;
        f.finish()?;
        if self.root.is_none()
            || self.owners.iter().any(Option::is_some)
            || self.pending.is_some()
            || self.ret != Some(exit)
            || cpu
                .memory
                .as_ref()
                .is_none_or(byte_memory::Memory::has_live_maps)
        {
            return err("fold incomplete native observation");
        }
        let (_, _, reads) = f.validator_progress()?;
        let expected = if f.open.is_none() && self.denied {
            Some(133)
        } else if f
            .open
            .as_ref()
            .is_some_and(|o| matches!(o.outcome, FileOpenOutcome::Denied(_)))
        {
            Some(131)
        } else if f.close == Some(FileClosePolicy::Error) {
            Some(135)
        } else if self.denied {
            Some(133)
        } else if reads
            .last()
            .is_some_and(|r| r.response == FileValidatorResponseKind::Error)
        {
            Some(130)
        } else if reads.last().is_some_and(|r| {
            r.role == FileValidatorReadRole::Probe && r.response == FileValidatorResponseKind::Data
        }) {
            Some(132)
        } else {
            None
        };
        if let Some(code) = expected {
            if exit != code
                || self.initial.is_some()
                || self.value.is_some()
                || !self.scratch.snapshot.is_empty()
            {
                return err("fold transport failure invoked application or returned wrong status");
            }
        } else if self.value.map(u64::from) != Some(exit)
            || self.scratch.phase != Phase::Done
            || self.final_state.is_none()
        {
            return err("fold missing application result");
        }
        Ok(())
    }
}

#[doc(hidden)]
pub fn model_closed_file_fold_elf(
    bytes: &[u8],
    fuel: u64,
    policy: FileValidatorPolicy<'_>,
    descriptor: &FileFoldFrame,
) -> Result<FileFoldObservation, String> {
    if bytes.len() > 16 * 1024 * 1024
        || fuel > 5_000_000
        || policy.max_bytes > 4096
        || policy.allow_mmap_at_most > 4096
    {
        return err("file fold model budget exceeded (inconclusive)");
    }

    let mut watch = Watch::new(
        Symbols::new(bytes, policy.max_bytes > 0)?,
        descriptor.clone(),
        policy.max_bytes,
        policy.allow_mmap_at_most,
    )?;
    let (elf, _, _, _, file) = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new(policy.allow_mmap_at_most)?),
        None,
        None,
        None,
        Some(file_io::Environment::new_validator(policy)?),
        Some(CallWatch::FileFold(&mut watch)),
    )?;
    Ok(FileFoldObservation {
        file: file
            .ok_or("lost fold file observation")?
            .finish_validator(elf)?,
        snapshot: watch.scratch.snapshot,
        initial: watch.initial,
        steps: watch.steps,
        final_state: watch.final_state,
        value: watch.value,
    })
}
