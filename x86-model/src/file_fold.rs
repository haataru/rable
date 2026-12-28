//! Opt-in decoded observation of the bounded file-fold fixture. Uses the
//! original file environment's threshold policy, not an arbitrary allocator.
//! No host launch, pathname selection or new syscall/instruction admission.
use super::closed_stream_fixture::fixed_fixture_symbols;
use super::file_fold_report_ledger::{FileFoldReportFrame, Ledger};
use super::file_fold_scratch::{Direction, Phase, Scratch, Window};
use super::{
    CallWatch, Cpu, ElfFileValidatorObservation, FileClosePolicy, FileOpenOutcome,
    FileValidatorPolicy, FileValidatorReadRole, FileValidatorResponseKind, Instruction, K, M, R,
    StreamFixtureScalar, byte_memory, err, file_io, model_observed,
};
use super::{ReportWriteObservation, ReportWriteReply, byte_stdio};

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
    Formatter,
    Write,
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
struct ReportMode {
    frame: FileFoldReportFrame,
    formatter: Range,
    writer: Range,
    offset: usize,
    size: usize,
    ledger: Option<Ledger>,
}
impl ReportMode {
    fn ledger(&self) -> Result<&Ledger, String> {
        self.ledger
            .as_ref()
            .ok_or("report ledger not initialized".into())
    }
    fn ledger_mut(&mut self) -> Result<&mut Ledger, String> {
        self.ledger
            .as_mut()
            .ok_or("report ledger not initialized".into())
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FileFoldReportObservation {
    /// Original source status stays in fold.value; file.elf.exit is the
    /// combined process status (write failure has a distinct exit code).
    pub fold: FileFoldObservation,
    pub words: Option<[u64; 3]>,
    pub writes: Vec<ReportWriteObservation>,
    pub unused_writes: usize,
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
    report: Option<ReportMode>,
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
            report: None,
        })
    }
    fn with_report(
        bytes: &[u8],
        frame: &FileFoldReportFrame,
        n: u64,
        threshold: u64,
    ) -> Result<Self, String> {
        let sym = Symbols::new(bytes, n > 0)?;
        let (offset, size) = frame.validate(n as usize, sym.main.1 - sym.main.0)?;
        // Distinct exact ordinary formatter root and existing one-byte runtime.
        let [formatter, writer] = fixed_fixture_symbols(
            bytes,
            [
                (b"rable_format_fn_0\0" as &[u8], 2),
                (b"rable_io_write_byte\0", 0x12),
            ],
        )?;
        let mut ranges = vec![
            sym.main,
            sym.init,
            sym.step,
            sym.finish,
            sym.new,
            sym.release,
            formatter,
            writer,
        ];
        ranges.extend(sym.read);
        ranges.sort_unstable();
        if ranges.windows(2).any(|p| p[0].1 > p[1].0) {
            return err("file fold report symbols overlap");
        }
        let mut watch = Self::new(sym, frame.fold.clone(), n, threshold)?;
        if offset != watch.scratch.slot_len() {
            return err("report scratch and old fold slot disagree");
        }
        watch.report = Some(ReportMode {
            frame: frame.clone(),
            formatter,
            writer,
            offset,
            size,
            ledger: None,
        });
        Ok(watch)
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
            Callee::Formatter => {
                if self.scratch.phase != Phase::Done
                    || self.final_state.is_none()
                    || self.value.is_none()
                    || self.owners.iter().any(Option::is_some)
                {
                    return err("formatter called before successful fold and cleanup");
                }
                let mode = self
                    .report
                    .as_ref()
                    .ok_or("formatter outside report profile")?;
                self.check_site(i, Some(mode.frame.formatter_site), mode.formatter.0)?;
                let words = Self::args(cpu, 1 + self.d.state_types.len())?;
                let rel =
                    u32::try_from(i.ip() - self.sym.main.0).map_err(|_| "formatter call offset")?;
                let mode = self.report.as_mut().unwrap();
                // Borrow the captured descriptor independently of mutable ledger.
                let frame = mode.frame.clone();
                mode.ledger_mut()?.formatter_enter(&frame, rel, &words)?;
            }
            Callee::Write => {
                if self.scratch.phase != Phase::Done || self.owners.iter().any(Option::is_some) {
                    return err("writer before successful fold and cleanup");
                }
                let mode = self
                    .report
                    .as_ref()
                    .ok_or("writer outside report profile")?;
                self.check_site(i, Some(mode.frame.write_site), mode.writer.0)?;
                let rel =
                    u32::try_from(i.ip() - self.sym.main.0).map_err(|_| "writer call offset")?;
                let mode = self.report.as_mut().unwrap();
                let frame = mode.frame.clone();
                mode.ledger_mut()?
                    .write_enter(&frame, rel, cpu.reg(R::RDI)?)?;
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
                if let Some(mode) = self.report.as_mut() {
                    let state = self
                        .final_state
                        .as_ref()
                        .ok_or("report missing final state")?;
                    mode.ledger_mut()?.completed_fold(state, result as u8)?;
                }
            }
            Callee::Formatter => self
                .report
                .as_mut()
                .ok_or("missing formatter report mode")?
                .ledger_mut()?
                .formatter_return(result)?,
            Callee::Write => self
                .report
                .as_mut()
                .ok_or("missing writer report mode")?
                .ledger_mut()?
                .write_return(result)?,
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
        if number == 1 {
            let mode = self
                .report
                .as_ref()
                .ok_or("stdout outside file-fold report profile")?;
            if self.pending.map(|p| p.role) != Some(Callee::Write)
                || !(mode.writer.0..mode.writer.1).contains(&i.ip())
                || self.scratch.phase != Phase::Done
                || self.owners.iter().any(Option::is_some)
                || self.ret.is_some()
            {
                return err("stdout outside checked file-fold writer activation");
            }
            let addr = cpu.reg(R::RSI)?;
            if cpu.reg(R::RSP)?.checked_sub(1) != Some(addr) {
                return err("file fold writer stack scratch differs");
            }
            cpu.file_fold_window
                .as_ref()
                .ok_or("missing file-fold window")?
                .syscall_scratch(addr, 1)?;
            let byte = u8::try_from(cpu.mem(addr, 1)?).map_err(|_| "invalid writer byte")?;
            mode.ledger()?
                .validate_syscall(cpu.reg(R::RDI)?, cpu.reg(R::RDX)?, byte)?;
            return Ok(());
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
                if let Some(mode) = self.report.as_mut() {
                    if a.offset >= mode.offset {
                        let addr = w
                            .base
                            .checked_add(a.offset as u64)
                            .ok_or("report slot address overflow")?;
                        mode.ledger_mut()?.access(
                            main,
                            addr,
                            &a.bytes[..a.width],
                            a.direction == Direction::Write,
                        )?;
                        continue;
                    }
                    if a.offset
                        .checked_add(a.width)
                        .is_none_or(|x| x > mode.offset)
                    {
                        return err("access crosses fold/report boundary");
                    }
                    if mode.ledger()?.can_load_final_state() {
                        self.scratch.report_state_load(a, main)?;
                        continue;
                    }
                }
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
                Some(Callee::Write) => {
                    let mode = self
                        .report
                        .as_mut()
                        .ok_or("writer syscall without report mode")?;
                    let events = &cpu
                        .stream
                        .as_ref()
                        .and_then(|env| env.report.as_ref())
                        .ok_or("missing report writes")?
                        .events;
                    if events.len() != mode.ledger()?.writes().len() + 1 {
                        return err("file fold write completed observation count differs");
                    }
                    let event = *events.last().ok_or("missing completed write")?;
                    let expected = match event.reply {
                        ReportWriteReply::Success => 1,
                        ReportWriteReply::ZeroProgress => 0,
                        ReportWriteReply::Error => (-9i64) as u64,
                    };
                    if cpu.reg(R::RAX)? != expected {
                        return err("file fold write response differs");
                    }
                    mode.ledger_mut()?.syscall_completed(
                        cpu.reg(R::RDI)?,
                        cpu.reg(R::RDX)?,
                        event.byte,
                        event.reply,
                    )?;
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
            cpu.file_fold_window = Some(if let Some(mode) = self.report.as_mut() {
                if mode.ledger.is_some() {
                    return err("duplicate file fold report window");
                }
                let ptr = base
                    .checked_add(mode.offset as u64)
                    .ok_or("private report slot address")?;
                mode.ledger = Some(Ledger::new(self.d.state_types.clone(), ptr)?);
                Window::new_report(base, mode.size)?
            } else {
                Window::new(base, self.scratch.slot_len())?
            });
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
        } else if self
            .report
            .as_ref()
            .is_some_and(|r| r.formatter.0 == cpu.ip)
        {
            Some(Callee::Formatter)
        } else if self.report.as_ref().is_some_and(|r| r.writer.0 == cpu.ip) {
            Some(Callee::Write)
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
        if let Some(mode) = &self.report {
            for (range, role) in [
                (mode.formatter, Callee::Formatter),
                (mode.writer, Callee::Write),
            ] {
                if (range.0..range.1).contains(&cpu.ip)
                    && self.pending.map(|p| p.role) != Some(role)
                {
                    return err("untracked entry into file fold formatter/writer");
                }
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
        } else if (self.report.is_none() && self.value.map(u64::from) != Some(exit))
            || self.scratch.phase != Phase::Done
            || self.final_state.is_none()
        {
            return err("fold missing application result");
        }
        if let Some(mode) = &self.report {
            let ledger = mode.ledger()?;
            ledger.finish(exit, expected.map(|v| v as u8))?;
            let stream = cpu.stream.as_ref().ok_or("missing report stream")?;
            if !stream.reads.is_empty()
                || stream
                    .report
                    .as_ref()
                    .is_none_or(|w| w.events.as_slice() != ledger.writes())
            {
                return err("file fold writer syscall trace differs");
            }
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

/// Separate opt-in fixed file+report observation. It uses the unchanged file
/// validator policy and existing one-byte ReportWrites environment; no host
/// file, stdout, executable or arbitrary path is involved.
#[doc(hidden)]
pub fn model_closed_file_fold_report_elf(
    bytes: &[u8],
    fuel: u64,
    policy: FileValidatorPolicy<'_>,
    frame: &FileFoldReportFrame,
    writes: &[ReportWriteReply],
) -> Result<FileFoldReportObservation, String> {
    if bytes.len() > 16 * 1024 * 1024
        || fuel > 5_000_000
        || policy.max_bytes > 4096
        || policy.allow_mmap_at_most > 4096
        || writes.len() > 32
    {
        return err("file fold report model budget exceeded (inconclusive)");
    }
    let mut watch = Watch::with_report(bytes, frame, policy.max_bytes, policy.allow_mmap_at_most)?;
    let (elf, _, stream, _, file) = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new(policy.allow_mmap_at_most)?),
        None,
        Some(byte_stdio::StreamEnvironment::new_file_fold_report(writes)?),
        None,
        Some(file_io::Environment::new_validator(policy)?),
        Some(CallWatch::FileFold(&mut watch)),
    )?;
    let mode = watch.report.take().ok_or("lost report mode")?;
    let ledger = mode.ledger.ok_or("lost report ledger")?;
    let events = stream
        .and_then(|s| s.report)
        .ok_or("lost report writes")?
        .events;
    if events.as_slice() != ledger.writes() {
        return err("combined model returned differing write trace");
    }
    let unused_writes = writes
        .len()
        .checked_sub(events.len())
        .ok_or("file fold write schedule underflow")?;
    Ok(FileFoldReportObservation {
        fold: FileFoldObservation {
            file: file
                .ok_or("lost report file observation")?
                .finish_validator(elf)?,
            snapshot: watch.scratch.snapshot,
            initial: watch.initial,
            steps: watch.steps,
            final_state: watch.final_state,
            value: watch.value,
        },
        words: ledger.words(),
        writes: events,
        unused_writes,
    })
}

/// Separate conjunctive original file watcher + private closure chronology.
/// Both observe one actual CPU step, and the original file contract remains
/// a mandatory independent conjunct of the new route.
pub(super) struct OwnWatch<'p> {
    outer: Watch,
    inner: super::own_fold_copy::Watch<'p>,
}
impl<'p> OwnWatch<'p> {
    fn new(outer: Watch, plan: &'p super::OwnFoldCopyPlan, fuel: u64) -> Result<Self, String> {
        Self::new_mode(outer, plan, None, fuel)
    }
    fn new_mode(
        outer: Watch,
        plan: &'p super::OwnFoldCopyPlan,
        stack: Option<&'p super::StackedCopyPlan>,
        fuel: u64,
    ) -> Result<Self, String> {
        use super::{FoldCopyRoot as Root, own_fold_copy::RootBinding};
        let site = |offset: Option<u32>| -> Result<Option<u64>, String> {
            offset
                .map(|off| {
                    outer
                        .sym
                        .main
                        .0
                        .checked_add(u64::from(off))
                        .ok_or_else(|| "own fold original root site overflow".into())
                })
                .transpose()
        };
        let mut bindings = vec![
            RootBinding {
                root: Root::Init,
                site: site(Some(outer.d.init_site))?,
                target: outer.sym.init,
            },
            RootBinding {
                root: Root::Step,
                site: site(outer.d.step_site)?,
                target: outer.sym.step,
            },
            RootBinding {
                root: Root::Finish,
                site: site(Some(outer.d.finish_site))?,
                target: outer.sym.finish,
            },
        ];
        if let Some(report) = &outer.report {
            bindings.push(RootBinding {
                root: Root::Formatter,
                site: site(Some(report.frame.formatter_site))?,
                target: report.formatter,
            });
        }
        let inner = match stack {
            Some(s) => super::own_fold_copy::Watch::new_stacked(plan, s, &bindings, fuel, 12)?,
            None => super::own_fold_copy::Watch::new(plan, &bindings, fuel)?,
        };
        Ok(Self { outer, inner })
    }
    pub(super) fn entry(&self) -> u64 {
        self.outer.entry()
    }
    pub(super) fn validate_entries(&self, image: &super::Image<'_>) -> Result<(), String> {
        self.inner.validate(image)
    }
    pub(super) fn before(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        self.outer.before(cpu, i)?;
        self.inner.before(cpu, i)
    }
    pub(super) fn accesses(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        self.outer.accesses(cpu, i)?;
        self.inner.after(cpu, i)
    }
    pub(super) fn entered(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
        self.outer.entered(cpu, i)
    }
    pub(super) fn finish(&self, cpu: &Cpu<'_>, exit: u64) -> Result<(), String> {
        self.outer.finish(cpu, exit)?;
        self.inner.finish()?;
        Ok(())
    }
}
#[derive(Debug, Eq, PartialEq)]
pub struct OwnFoldCopyObservation {
    pub fold: FileFoldObservation,
    pub closure: super::FoldCopyStats,
}
#[derive(Debug, Eq, PartialEq)]
pub struct OwnFoldCopyReportObservation {
    pub report: FileFoldReportObservation,
    pub closure: super::FoldCopyStats,
}

/// Private decoded conditional callback validation on the exact retained
/// fixed-file image. Existing acquisition and state-scratch observer stays
/// unchanged; no host file or generated process is consulted.
#[doc(hidden)]
pub fn model_closed_own_fold_copy_elf(
    bytes: &[u8],
    fuel: u64,
    policy: FileValidatorPolicy<'_>,
    descriptor: &FileFoldFrame,
    closure: &super::OwnFoldCopyPlan,
) -> Result<OwnFoldCopyObservation, String> {
    model_own_fold_copy_mode(bytes, fuel, policy, descriptor, closure, None)
}
/// Separate original Fold12 ABI; legacy register-only admission stays closed.
#[doc(hidden)]
pub fn model_closed_own_stacked_fold_copy_elf(
    bytes: &[u8],
    fuel: u64,
    policy: FileValidatorPolicy<'_>,
    descriptor: &FileFoldFrame,
    closure: &super::OwnFoldCopyPlan,
    stack: &super::StackedCopyPlan,
) -> Result<OwnFoldCopyObservation, String> {
    model_own_fold_copy_mode(bytes, fuel, policy, descriptor, closure, Some(stack))
}
fn model_own_fold_copy_mode(
    bytes: &[u8],
    fuel: u64,
    policy: FileValidatorPolicy<'_>,
    descriptor: &FileFoldFrame,
    closure: &super::OwnFoldCopyPlan,
    stack: Option<&super::StackedCopyPlan>,
) -> Result<OwnFoldCopyObservation, String> {
    if bytes.len() > 16 * 1024 * 1024
        || fuel > 5_000_000
        || policy.max_bytes > 4096
        || policy.allow_mmap_at_most > 4096
    {
        return err("own fold Copy original model budget exceeded (inconclusive)");
    }
    let watch = Watch::new(
        Symbols::new(bytes, policy.max_bytes > 0)?,
        descriptor.clone(),
        policy.max_bytes,
        policy.allow_mmap_at_most,
    )?;
    let mut watch = match stack {
        Some(s) => OwnWatch::new_mode(watch, closure, Some(s), fuel)?,
        None => OwnWatch::new(watch, closure, fuel)?,
    };
    let (elf, _, _, _, file) = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new(policy.allow_mmap_at_most)?),
        None,
        None,
        None,
        Some(file_io::Environment::new_validator(policy)?),
        Some(CallWatch::OwnFoldCopy(&mut watch)),
    )?;
    let closure = watch.inner.finish()?;
    let outer = watch.outer;
    Ok(OwnFoldCopyObservation {
        fold: FileFoldObservation {
            file: file
                .ok_or("lost own fold Copy file observation")?
                .finish_validator(elf)?,
            snapshot: outer.scratch.snapshot,
            initial: outer.initial,
            steps: outer.steps,
            final_state: outer.final_state,
            value: outer.value,
        },
        closure,
    })
}
#[doc(hidden)]
pub fn model_closed_own_fold_copy_report_elf(
    bytes: &[u8],
    fuel: u64,
    policy: FileValidatorPolicy<'_>,
    descriptor: &FileFoldReportFrame,
    writes: &[ReportWriteReply],
    closure: &super::OwnFoldCopyPlan,
) -> Result<OwnFoldCopyReportObservation, String> {
    model_own_fold_copy_report_mode(bytes, fuel, policy, descriptor, writes, closure, None)
}
#[doc(hidden)]
pub fn model_closed_own_stacked_fold_copy_report_elf(
    bytes: &[u8],
    fuel: u64,
    policy: FileValidatorPolicy<'_>,
    descriptor: &FileFoldReportFrame,
    writes: &[ReportWriteReply],
    closure: &super::OwnFoldCopyPlan,
    stack: &super::StackedCopyPlan,
) -> Result<OwnFoldCopyReportObservation, String> {
    model_own_fold_copy_report_mode(
        bytes,
        fuel,
        policy,
        descriptor,
        writes,
        closure,
        Some(stack),
    )
}
fn model_own_fold_copy_report_mode(
    bytes: &[u8],
    fuel: u64,
    policy: FileValidatorPolicy<'_>,
    descriptor: &FileFoldReportFrame,
    writes: &[ReportWriteReply],
    closure: &super::OwnFoldCopyPlan,
    stack: Option<&super::StackedCopyPlan>,
) -> Result<OwnFoldCopyReportObservation, String> {
    if bytes.len() > 16 * 1024 * 1024
        || fuel > 5_000_000
        || policy.max_bytes > 4096
        || policy.allow_mmap_at_most > 4096
        || writes.len() > 32
    {
        return err("own fold Copy report model budget exceeded (inconclusive)");
    }
    let outer = Watch::with_report(
        bytes,
        descriptor,
        policy.max_bytes,
        policy.allow_mmap_at_most,
    )?;
    let mut watch = match stack {
        Some(s) => OwnWatch::new_mode(outer, closure, Some(s), fuel)?,
        None => OwnWatch::new(outer, closure, fuel)?,
    };
    let (elf, _, stream, _, file) = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new(policy.allow_mmap_at_most)?),
        None,
        Some(byte_stdio::StreamEnvironment::new_file_fold_report(writes)?),
        None,
        Some(file_io::Environment::new_validator(policy)?),
        Some(CallWatch::OwnFoldCopy(&mut watch)),
    )?;
    let closure = watch.inner.finish()?;
    let mut outer = watch.outer;
    let mode = outer
        .report
        .take()
        .ok_or("lost own fold Copy report mode")?;
    let ledger = mode.ledger.ok_or("lost own fold Copy report ledger")?;
    let events = stream
        .and_then(|s| s.report)
        .ok_or("lost own fold Copy report writes")?
        .events;
    if events.as_slice() != ledger.writes() {
        return err("own fold Copy original writer traces differ");
    }
    let unused_writes = writes
        .len()
        .checked_sub(events.len())
        .ok_or("own fold Copy report write underflow")?;
    Ok(OwnFoldCopyReportObservation {
        report: FileFoldReportObservation {
            fold: FileFoldObservation {
                file: file
                    .ok_or("lost own fold Copy report file observation")?
                    .finish_validator(elf)?,
                snapshot: outer.scratch.snapshot,
                initial: outer.initial,
                steps: outer.steps,
                final_state: outer.final_state,
                value: outer.value,
            },
            words: ledger.words(),
            writes: events,
            unused_writes,
        },
        closure,
    })
}

#[cfg(test)]
mod report_cpu_tests {
    use super::*;
    use crate::{Decoder, DecoderOptions, Flags, Image, Reg, STACK_TOP};
    use std::collections::BTreeMap;
    const MAIN: u64 = 0x2000;
    const FORMAT: u64 = 0x3000;
    const WRITER: u64 = 0x4000;
    const ROOT_SP: u64 = STACK_TOP - 8;
    const RBP: u64 = ROOT_SP - 8;
    const SP: u64 = RBP - 256;
    const SLOT: u64 = SP + 64;
    const REPORT: u64 = SLOT + 16;
    const FMT_SITE: u32 = 0x40;
    const WRITE_SITE: u32 = 0x80;
    fn synthetic<'a>(replies: &'a [ReportWriteReply], success: bool) -> (Cpu<'a>, Watch) {
        let d = FileFoldFrame {
            frame_size: 256,
            slot_offset: 64,
            state_types: vec![StreamFixtureScalar::U64],
            read_site: None,
            init_site: 0x10,
            step_site: None,
            finish_site: 0x20,
        };
        let frame = FileFoldReportFrame {
            fold: d.clone(),
            formatter_site: FMT_SITE,
            write_site: WRITE_SITE,
        };
        let symbols = Symbols {
            main: (MAIN, MAIN + 0x100),
            init: (0x5000, 0x5100),
            step: (0x6000, 0x6100),
            finish: (0x7000, 0x7100),
            new: (0x8000, 0x8100),
            release: (0x9000, 0x9100),
            read: None,
        };
        let (offset, size) = frame.validate(0, 0x100).unwrap();
        let mut watch = Watch::new(symbols, d, 0, 4096).unwrap();
        let mut ledger = Ledger::new(vec![StreamFixtureScalar::U64], REPORT).unwrap();
        if success {
            // Deliberately seed only the post-fold boundary for isolated
            // CPU hook regression. This is not a modeled acquisition or
            // source/formatter program; those need the actual emitted ELF.
            ledger.completed_fold(&[17], 42).unwrap();
            watch.scratch.phase = Phase::Done;
            watch.final_state = Some(vec![17]);
            watch.value = Some(42);
        }
        watch.root = Some((0x1005, ROOT_SP));
        watch.report = Some(ReportMode {
            frame,
            formatter: (FORMAT, FORMAT + 0x100),
            writer: (WRITER, WRITER + 0x100),
            offset,
            size,
            ledger: Some(ledger),
        });
        let mut cpu = Cpu {
            image: Image {
                entry: 0x1000,
                byte_profile: false,
                code: vec![],
                readonly: vec![],
            },
            r: [Reg::default(); 16],
            stack: BTreeMap::new(),
            file_fold_window: Some(Window::new_report(SLOT, size).unwrap()),
            mini_stack: None,
            fixture_result: None,
            repeated_state_slot: None,
            resource_frames: vec![],
            memory: Some(byte_memory::Memory::new(4096).unwrap()),
            stdio: None,
            stream: Some(byte_stdio::StreamEnvironment::new_file_fold_report(replies).unwrap()),
            bulk: None,
            file: None,
            xmm: [None; 16],
            flags: Flags::default(),
            ip: MAIN + u64::from(FMT_SITE),
        };
        cpu.setreg(R::RSP, SP).unwrap();
        cpu.setreg(R::RBP, RBP).unwrap();
        (cpu, watch)
    }
    fn step(cpu: &mut Cpu<'_>, watch: &mut Watch, code: &[u8]) -> Result<(), String> {
        let i = Decoder::with_ip(64, code, cpu.ip, DecoderOptions::NONE).decode();
        watch.before(cpu, &i)?;
        if let Some(window) = &cpu.file_fold_window {
            window.begin()
        }
        if cpu.step(&i)?.is_some() {
            return err("unexpected synthetic process exit");
        }
        watch.accesses(cpu, &i)?;
        watch.entered(cpu, &i)
    }
    fn call(cpu: &mut Cpu<'_>, watch: &mut Watch, dest: u64) -> Result<(), String> {
        let displacement = (dest as i64 - (cpu.ip + 5) as i64) as i32;
        let mut bytes = [0xe8, 0, 0, 0, 0];
        bytes[1..].copy_from_slice(&displacement.to_le_bytes());
        step(cpu, watch, &bytes)
    }
    fn formatted(cpu: &mut Cpu<'_>, watch: &mut Watch, used: u64) -> Result<(), String> {
        cpu.setreg(R::RDI, REPORT)?;
        cpu.setreg(R::RSI, 17)?;
        call(cpu, watch, FORMAT)?;
        for (i, w) in [
            u64::from_le_bytes(*b"abcdefgh"),
            u64::from_le_bytes(*b"ijklmnop"),
            used,
        ]
        .into_iter()
        .enumerate()
        {
            cpu.setreg(R::RAX, w)?;
            if i == 0 {
                step(cpu, watch, &[0x48, 0x89, 0x07])?
            } else {
                step(cpu, watch, &[0x48, 0x89, 0x47, (8 * i) as u8])?
            }
        }
        step(cpu, watch, &[0x31, 0xc0])?;
        step(cpu, watch, &[0xc3])?;
        for i in 0..3 {
            if i == 0 {
                step(cpu, watch, &[0x48, 0x8b, 0x07])?
            } else {
                step(cpu, watch, &[0x48, 0x8b, 0x47, (8 * i) as u8])?
            }
        }
        Ok(())
    }
    fn write(
        cpu: &mut Cpu<'_>,
        watch: &mut Watch,
        b: u8,
        reply: ReportWriteReply,
    ) -> Result<(), String> {
        cpu.ip = MAIN + u64::from(WRITE_SITE);
        cpu.setreg(R::RDI, u64::from(b))?;
        call(cpu, watch, WRITER)?;
        step(cpu, watch, &[0x40, 0x88, 0x7c, 0x24, 0xff])?;
        cpu.setreg(R::RAX, 1)?;
        cpu.setreg(R::RDI, 1)?;
        cpu.setreg(R::RSI, cpu.reg(R::RSP)? - 1)?;
        cpu.setreg(R::RDX, 1)?;
        step(cpu, watch, &[0x0f, 0x05])?;
        match reply {
            ReportWriteReply::Success => step(cpu, watch, &[0x31, 0xc0])?,
            _ => step(cpu, watch, &[0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff])?,
        };
        step(cpu, watch, &[0xc3])
    }
    #[test]
    fn decoded_report_hooks_preserve_one_byte_transcript_and_exact_failure_positions() {
        for failure in [ReportWriteReply::ZeroProgress, ReportWriteReply::Error] {
            for k in 0..=16 {
                let mut replies = vec![ReportWriteReply::Success; k];
                if k < 16 {
                    replies.push(failure);
                }
                replies.push(ReportWriteReply::Error); // intentionally unused
                let (mut cpu, mut watch) = synthetic(&replies, true);
                formatted(&mut cpu, &mut watch, 16).unwrap();
                for (i, b) in b"abcdefghijklmnop"[..k].iter().enumerate() {
                    write(&mut cpu, &mut watch, *b, replies[i]).unwrap()
                }
                if k < 16 {
                    write(&mut cpu, &mut watch, b"abcdefghijklmnop"[k], failure).unwrap()
                }
                let ledger = watch.report.as_ref().unwrap().ledger().unwrap();
                let exit = if k == 16 { 42 } else { 136 };
                ledger.finish(exit, None).unwrap();
                let events = &cpu.stream.as_ref().unwrap().report.as_ref().unwrap().events;
                assert_eq!(events.as_slice(), ledger.writes());
                assert_eq!(
                    events
                        .iter()
                        .filter(|w| w.reply == ReportWriteReply::Success)
                        .count(),
                    k
                );
                assert_eq!(watch.value, Some(42));
            }
        }
        let (mut cpu, mut watch) = synthetic(&[], true);
        formatted(&mut cpu, &mut watch, 0).unwrap();
        watch
            .report
            .as_ref()
            .unwrap()
            .ledger()
            .unwrap()
            .finish(42, None)
            .unwrap();
        assert!(
            cpu.stream
                .as_ref()
                .unwrap()
                .report
                .as_ref()
                .unwrap()
                .events
                .is_empty()
        );
    }
    #[test]
    fn decoded_report_hooks_reject_before_success_and_wrong_writer_byte() {
        let (mut cpu, mut watch) = synthetic(&[], false);
        assert!(formatted(&mut cpu, &mut watch, 1).is_err());
        let (mut cpu, mut watch) = synthetic(&[ReportWriteReply::Success], true);
        formatted(&mut cpu, &mut watch, 1).unwrap();
        assert!(write(&mut cpu, &mut watch, b'x', ReportWriteReply::Success).is_err());
        assert!(
            cpu.stream
                .as_ref()
                .unwrap()
                .report
                .as_ref()
                .unwrap()
                .events
                .is_empty()
        );
    }
}
