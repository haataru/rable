//! Private path-image runtime dispatch helpers. Called only by the exact
//! instruction/activation observer; no host calls or filesystem access.
use super::path_image_transport::{
    PathImageBuffer, PathImageReply, PathImageStage, PathImageTransportLedger,
};
use super::{Cpu, Flags, R, Reg, err, gpr};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum RuntimeKind {
    New,
    Push,
    Read,
    Len,
    Release,
    PathValid,
    PairValid,
    ReaderOpen,
    ReaderRead,
    ReaderClose,
    WriterCreate,
    WriterWrite,
    WriterClose,
}
impl RuntimeKind {
    pub(super) fn from_name(name: &str) -> Result<Self, String> {
        Ok(match name {
            "rable_buffer_new" => Self::New,
            "rable_buffer_push" => Self::Push,
            "rable_buffer_read" => Self::Read,
            "rable_buffer_len" => Self::Len,
            "rable_buffer_release" => Self::Release,
            "rable_file_path_valid" => Self::PathValid,
            "rable_path_pair_validate" => Self::PairValid,
            "rable_file_open_readonly" => Self::ReaderOpen,
            "rable_file_read_into" => Self::ReaderRead,
            "rable_file_close" => Self::ReaderClose,
            "rable_file_create_new" => Self::WriterCreate,
            "rable_file_write_from" => Self::WriterWrite,
            "rable_file_writer_close" => Self::WriterClose,
            _ => return err("unrecognized path driver runtime entry"),
        })
    }
    pub(super) fn args(self, cpu: &Cpu<'_>) -> Result<[u64; 4], String> {
        let count = match self {
            Self::Push | Self::Read | Self::PairValid => 2,
            Self::ReaderRead => 3,
            Self::WriterWrite => 4,
            _ => 1,
        };
        let mut args = [0; 4];
        for (i, r) in [R::RDI, R::RSI, R::RDX, R::RCX]
            .into_iter()
            .take(count)
            .enumerate()
        {
            args[i] = cpu.reg(r)?;
        }
        Ok(args)
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BufferImage {
    pub token: u64,
    pub base: u64,
    pub len: usize,
    pub bytes: Vec<u8>,
}
impl BufferImage {
    pub(super) fn view(&self) -> PathImageBuffer<'_> {
        PathImageBuffer {
            token: self.token,
            base: self.base,
            capacity: self.bytes.len(),
            initialized: &self.bytes[..self.len],
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BufferTable {
    pub next: u64,
    pub buffers: BTreeMap<u64, BufferImage>,
}
impl BufferTable {
    /// Independently authenticated opt-in repr(C) state: 16 rows of 4
    /// words then exact next token. No host memory or runtime-supplied
    /// description of initialized bytes is accepted.
    pub(super) fn capture(cpu: &Cpu<'_>, state: u64) -> Result<Self, String> {
        let memory = cpu.memory.as_ref().ok_or("missing path model memory")?;
        let raw = memory.path_image_static(state, 520)?;
        let word = |i: usize| u64::from_le_bytes(raw[i * 8..i * 8 + 8].try_into().unwrap());
        let next = word(64);
        if !(1..=6).contains(&next) {
            return err("path Buffer token frontier outside fixed graph");
        }
        let mut buffers = BTreeMap::new();
        let mut mappings = vec![];
        for i in 0..16 {
            let [token, base, cap, len] = std::array::from_fn(|j| word(i * 4 + j));
            if token == 0 {
                if base | cap | len != 0 {
                    return err("retired Buffer row not cleared");
                }
                continue;
            }
            if token >= next || ![1, 32, 64, 312].contains(&cap) || len > cap || base == 0 {
                return err("invalid live initialized Buffer row");
            }
            let bytes = memory.path_image_mapping(base, cap as usize)?;
            if buffers
                .insert(
                    token,
                    BufferImage {
                        token,
                        base,
                        len: len as usize,
                        bytes,
                    },
                )
                .is_some()
            {
                return err("duplicate path Buffer token");
            }
            mappings.push((base, cap as usize));
        }
        let mut live = memory.path_image_map_catalog();
        live.sort_unstable();
        mappings.sort_unstable();
        if live != mappings {
            return err("path Buffer mapping/descriptor catalog differs");
        }
        Ok(Self { next, buffers })
    }
    pub(super) fn buffer(&self, t: u64) -> Result<&BufferImage, String> {
        self.buffers
            .get(&t)
            .ok_or("unknown path Buffer token".into())
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum RawEffect {
    Mapped { base: u64, cap: usize },
    Released,
    Read(Vec<u8>),
    Write,
}
#[derive(Clone, Debug)]
pub(super) struct ActiveRuntime {
    pub kind: RuntimeKind,
    pub args: [u64; 4],
    pub before: BufferTable,
    pub entry_sp: u64,
    pub effect: Option<RawEffect>,
}
impl ActiveRuntime {
    fn one_effect(&self) -> Result<(), String> {
        if self.effect.is_some() {
            err("extra raw effect in one runtime activation")
        } else {
            Ok(())
        }
    }
}
pub(super) enum RawResult {
    Continue,
    Missing(PathImageStage),
}

fn window(cpu: &Cpu<'_>, active: &ActiveRuntime, addr: u64, len: usize) -> Result<(), String> {
    cpu.file_stack_range(addr, len)?;
    if addr
        < cpu
            .reg(R::RSP)?
            .checked_sub(128)
            .ok_or("runtime stack red zone underflow")?
    {
        return err("runtime scratch below live stack red zone");
    }
    if addr
        .checked_add(len as u64)
        .is_none_or(|end| end > active.entry_sp)
    {
        return err("metadata/path scratch aliases caller frame or return address");
    }
    Ok(())
}
fn c_string(
    cpu: &Cpu<'_>,
    active: &ActiveRuntime,
    addr: u64,
    max: usize,
    on_stack: bool,
) -> Result<Vec<u8>, String> {
    let s = cpu.file_c_string(addr, max, on_stack)?;
    if on_stack {
        window(cpu, active, addr, s.len() + 1)?;
    }
    Ok(s)
}
fn raw_reply(cpu: &mut Cpu<'_>, next: u64, value: u64) -> Result<RawResult, String> {
    cpu.ip = next;
    cpu.setreg(R::RAX, value)?;
    cpu.setreg(R::RCX, next)?;
    cpu.r[gpr(R::R11)?.0] = Reg::default();
    cpu.flags = Flags::default();
    Ok(RawResult::Continue)
}
fn reply(cpu: &mut Cpu<'_>, next: u64, result: PathImageReply<i64>) -> Result<RawResult, String> {
    match result {
        PathImageReply::Reply(v) => raw_reply(cpu, next, v as u64),
        PathImageReply::Missing(s) => Ok(RawResult::Missing(s)),
    }
}

/// Actual register/PC continuation of one authenticated runtime syscall.
/// Caller must first prove the exact runtime site and active export role.
/// A missing read/write/open/close response stops before any CPU register,
/// descriptor or memory transition; no fabricated cleanup.
pub(super) fn dispatch(
    cpu: &mut Cpu<'_>,
    ledger: &mut PathImageTransportLedger<'_>,
    active: &mut ActiveRuntime,
    next: u64,
    state: u64,
) -> Result<RawResult, String> {
    use RuntimeKind::*;
    let n = cpu.reg(R::RAX)?;
    let fd = cpu.reg(R::RDI)?;
    match (active.kind, n) {
        (New, 9) => {
            active.one_effect()?;
            let args = [
                fd,
                cpu.reg(R::RSI)?,
                cpu.reg(R::RDX)?,
                cpu.reg(R::R10)?,
                cpu.reg(R::R8)?,
                cpu.reg(R::R9)?,
            ];
            if args[1] != active.args[0] || ![1, 32, 64, 312].contains(&args[1]) {
                return err("actual mmap differs from bounded Buffer allocation");
            }
            let base = cpu
                .memory
                .as_mut()
                .ok_or("missing path memory")?
                .map(args)?;
            if base == 0 || (base as i64) < 0 {
                return err("path allocation refusal not in ordinary successful-allocation gate");
            }
            active.effect = Some(RawEffect::Mapped {
                base,
                cap: args[1] as usize,
            });
            raw_reply(cpu, next, base)
        }
        (Release, 11) => {
            active.one_effect()?;
            let b = active.before.buffer(active.args[0])?;
            let len = cpu.reg(R::RSI)?;
            if fd != b.base || len != b.bytes.len() as u64 {
                return err("actual unmap not exact retiring Buffer");
            }
            let status = cpu
                .memory
                .as_mut()
                .ok_or("missing path memory")?
                .unmap(fd, len)?;
            active.effect = Some(RawEffect::Released);
            raw_reply(cpu, next, status)
        }
        (ReaderOpen | WriterCreate, 257) => {
            let (addr, flags, mode) = (cpu.reg(R::RSI)?, cpu.reg(R::RDX)?, cpu.reg(R::R10)?);
            // Existing-reader model distinguishes the readonly internal
            // proc directory literal from copied private pathname/digits.
            let internal = active.kind == ReaderOpen && flags & 0o200000 != 0;
            let path = c_string(cpu, active, addr, if internal { 13 } else { 32 }, !internal)?;
            reply(cpu, next, ledger.openat(fd, &path, flags, mode)?)
        }
        (ReaderOpen | WriterCreate, 332) => {
            let (path, flags, mask, out) = (
                cpu.reg(R::RSI)?,
                cpu.reg(R::RDX)?,
                cpu.reg(R::R10)?,
                cpu.reg(R::R8)?,
            );
            let name = c_string(cpu, active, path, 0, false)?;
            window(cpu, active, out, 256)?;
            let (ret, fields) = ledger.statx(fd, &name, flags, mask)?;
            cpu.file_stack_forget(out, 256)?;
            if let Some(fields) = fields {
                cpu.file_stack_write(out, &fields.mask.to_le_bytes())?;
                cpu.file_stack_write(out + 28, &fields.mode.to_le_bytes())?;
                cpu.file_stack_write(out + 32, &fields.ino.to_le_bytes())?;
                cpu.file_stack_write(out + 136, &fields.major.to_le_bytes())?;
                cpu.file_stack_write(out + 140, &fields.minor.to_le_bytes())?;
            }
            raw_reply(cpu, next, ret)
        }
        (ReaderOpen | WriterCreate, 138) => {
            let out = cpu.reg(R::RSI)?;
            window(cpu, active, out, 120)?;
            let (ret, fs) = ledger.fstatfs(fd)?;
            cpu.file_stack_forget(out, 120)?;
            if let Some(fs) = fs {
                cpu.file_stack_write(out, &fs.to_le_bytes())?;
            }
            raw_reply(cpu, next, ret)
        }
        (ReaderOpen | WriterCreate | ReaderClose | WriterClose, 3) => {
            reply(cpu, next, ledger.close_fd(fd)?)
        }
        (ReaderRead, 0) => {
            active.one_effect()?;
            let address = cpu.reg(R::RSI)?;
            let requested = cpu.reg(R::RDX)?;
            if requested != active.args[2] || BufferTable::capture(cpu, state)? != active.before {
                return err("actual read syscall differs from entry request or prior Buffer state");
            }
            let b = active.before.buffer(active.args[1])?;
            match ledger.read_request(fd, active.args[0], b.view(), address, requested as usize)? {
                PathImageReply::Missing(s) => Ok(RawResult::Missing(s)),
                PathImageReply::Reply((raw, bytes)) => {
                    if !bytes.is_empty() {
                        cpu.memory
                            .as_mut()
                            .ok_or("missing path read mapping")?
                            .write_bulk_prefix(address, requested, &bytes)?;
                    }
                    active.effect = Some(RawEffect::Read(bytes));
                    raw_reply(cpu, next, raw as u64)
                }
            }
        }
        (WriterWrite, 1) => {
            active.one_effect()?;
            let address = cpu.reg(R::RSI)?;
            let requested = cpu.reg(R::RDX)?;
            if requested != active.args[3] || BufferTable::capture(cpu, state)? != active.before {
                return err(
                    "actual write syscall differs from entry request or immutable Buffer state",
                );
            }
            let b = active.before.buffer(active.args[1])?;
            match ledger.write_request(
                fd,
                active.args[0],
                b.view(),
                active.args[2] as usize,
                address,
                requested as usize,
            )? {
                PathImageReply::Missing(s) => Ok(RawResult::Missing(s)),
                PathImageReply::Reply(raw) => {
                    active.effect = Some(RawEffect::Write);
                    raw_reply(cpu, next, raw as u64)
                }
            }
        }
        _ => err("raw syscall outside exact active path runtime role"),
    }
}

fn strict_path(b: &BufferImage) -> bool {
    (1..=32).contains(&b.len)
        && !b.bytes[..b.len].contains(&0)
        && std::str::from_utf8(&b.bytes[..b.len]).is_ok()
}
fn mapped_read_window(
    events: &[super::byte_memory::PathImageMapAccess],
    buffers: &[&BufferImage],
) -> bool {
    events.iter().all(|e| {
        !e.write
            && buffers.iter().any(|b| {
                e.address
                    .checked_sub(b.base)
                    .and_then(|i| usize::try_from(i).ok())
                    .is_some_and(|i| i < b.len && b.bytes[i] == e.byte)
            })
    })
}
/// Observe the actual helper result and full post-state. Decoded heap
/// accesses are independently logged, unlike observation snapshots.
pub(super) fn runtime_return(
    cpu: &mut Cpu<'_>,
    state: u64,
    ledger: &mut PathImageTransportLedger<'_>,
    active: ActiveRuntime,
) -> Result<BufferTable, String> {
    use RuntimeKind::*;
    let result = cpu.reg(R::RAX)?;
    let events = cpu
        .memory
        .as_mut()
        .ok_or("missing path memory")?
        .finish_path_image_runtime()?;
    let after = BufferTable::capture(cpu, state)?;
    let mut want = active.before.clone();
    let a = active.args;
    match active.kind {
        New => {
            let Some(RawEffect::Mapped { base, cap }) = active.effect else {
                return err("new Buffer missing actual mapping");
            };
            if result != want.next || cap as u64 != a[0] || !events.is_empty() {
                return err("actual allocation result/frontier/access differs");
            }
            want.buffers.insert(
                result,
                BufferImage {
                    token: result,
                    base,
                    len: 0,
                    bytes: vec![0; cap],
                },
            );
            want.next += 1;
        }
        Release => {
            if active.effect != Some(RawEffect::Released)
                || result != 0
                || want.buffers.remove(&a[0]).is_none()
                || !events.is_empty()
            {
                return err("actual release identity, result or footprint differs");
            }
        }
        Push => {
            let b = want.buffers.get_mut(&a[0]).ok_or("push owner missing")?;
            if a[1] > 255
                || b.len >= b.bytes.len()
                || result != 0
                || active.effect.is_some()
                || events
                    != [super::byte_memory::PathImageMapAccess {
                        address: b.base + b.len as u64,
                        byte: a[1] as u8,
                        write: true,
                    }]
            {
                return err("actual push result or exact single-byte store differs");
            }
            b.bytes[b.len] = a[1] as u8;
            b.len += 1;
        }
        Read => {
            let b = want.buffer(a[0])?;
            let i = usize::try_from(a[1]).map_err(|_| "read index overflow")?;
            let byte = *b
                .bytes
                .get(i)
                .filter(|_| i < b.len)
                .ok_or("read index outside initialized Buffer")?;
            if result != u64::from(byte)
                || events
                    != [super::byte_memory::PathImageMapAccess {
                        address: b.base + a[1],
                        byte,
                        write: false,
                    }]
                || active.effect.is_some()
            {
                return err("actual Buffer read/result footprint differs");
            }
        }
        Len => {
            if result != want.buffer(a[0])?.len as u64
                || active.effect.is_some()
                || !events.is_empty()
            {
                return err("actual Buffer length result differs");
            }
        }
        PathValid => {
            let b = want.buffer(a[0])?;
            if result != u64::from(strict_path(b))
                || active.effect.is_some()
                || !mapped_read_window(&events, &[b])
            {
                return err("actual strict path validation or read window differs");
            }
        }
        PairValid => {
            let (i, o) = (want.buffer(a[0])?, want.buffer(a[1])?);
            let status = if !strict_path(i) {
                128
            } else if !strict_path(o) {
                129
            } else if i.bytes[..i.len] == o.bytes[..o.len] {
                130
            } else {
                0
            };
            if result != status || active.effect.is_some() || !mapped_read_window(&events, &[i, o])
            {
                return err("actual pair validation differs");
            }
            ledger.validate_paths(status as u8, Some(i.view()), Some(o.view()))?;
        }
        ReaderOpen => {
            let b = want.buffer(a[0])?;
            if active.effect.is_some() || !mapped_read_window(&events, &[b]) {
                return err("reader path helper accessed an unrelated mapped byte");
            }
            ledger.reader_open_return(result)?;
        }
        ReaderRead => {
            let Some(RawEffect::Read(data)) = active.effect else {
                return err("reader helper omitted actual raw read");
            };
            if !events.is_empty() {
                return err("unexpected decoded heap access in reader syscall helper");
            }
            let b = want.buffers.get_mut(&a[1]).ok_or("read owner missing")?;
            let end = b
                .len
                .checked_add(data.len())
                .filter(|&n| n <= b.bytes.len())
                .ok_or("read exceeds initialized extent")?;
            b.bytes[b.len..end].copy_from_slice(&data);
            b.len = end;
            ledger.read_return(result as i64, after.buffer(a[1])?.view())?;
        }
        ReaderClose => {
            if active.effect.is_some() || !events.is_empty() {
                return err("reader close touched heap");
            }
            ledger.reader_close_return(result as i64)?;
        }
        WriterCreate => {
            let b = want.buffer(a[0])?;
            if active.effect.is_some() || !mapped_read_window(&events, &[b]) {
                return err("writer create touched unrelated mapped byte");
            }
            ledger.writer_create_return(result)?;
        }
        WriterWrite => {
            if active.effect != Some(RawEffect::Write) || !events.is_empty() {
                return err("writer omitted raw write or accessed heap unexpectedly");
            }
            ledger.write_return(result as i64, after.buffer(a[1])?.view())?;
        }
        WriterClose => {
            if active.effect.is_some() || !events.is_empty() {
                return err("writer close touched heap");
            }
            ledger.writer_close_return(result as i64)?;
        }
    }
    if after != want {
        return err("actual runtime post-state/initialized bytes/frame differs");
    }
    Ok(after)
}
