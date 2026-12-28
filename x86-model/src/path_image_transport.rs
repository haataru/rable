//! Private two-path transport ledger for a future exact decoded driver.
//! No host filesystem, descriptors or pointers. The decoder must separately
//! authenticate caller PCs, actual mapped buffers, raw syscall arguments and
//! observed writes. This ledger never admits an image or synthesizes target
//! bytes. It checks actual captured input, prepared data and output bytes.
use super::{
    FileClosePolicy, FileOpenOutcome, FileOpenPolicy, PathPairClassification,
    PathPairStartObservation, err,
};
use crate::file_io::{DescriptorEvent, Environment, FilePolicy, StatFields};

const MAX_INPUT: usize = 64;
const MAX_OUTPUT: usize = 312;
const WORDS: usize = 39;
const READER: u64 = 42;
const WRITER: u64 = 53;
const READER_TOKEN: u64 = (2u64 << 62) | 1;
const WRITER_TOKEN: u64 = (3u64 << 62) | 1;
const AT_FDCWD: u64 = (-100i64) as u64;
const CREATE_FLAGS: u64 = 1 | 0o100 | 0o200 | 0o400000 | 0o2000000 | 0o400;
const READ_OPEN_FLAGS: u64 = 0o10000000 | 0o400000 | 0o2000000;
const EIO: i64 = -5;
const EEXIST: i64 = -17;
const ENOENT: i64 = -2;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PathImageRead<'a> {
    Data(&'a [u8]),
    Eof,
    Error,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PathImageWrite {
    Progress(usize),
    Zero,
    Error,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PathWriterReject {
    Stat,
    MissingMask,
    NotRegular,
    Filesystem,
    UnsupportedFilesystem,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PathWriterCreate {
    Created,
    Exists,
    Denied,
    CreatedRejected(PathWriterReject),
}
#[derive(Clone, Copy, Debug)]
pub struct PathImageTransportPolicy<'a> {
    pub argc: u64,
    pub input: &'a [u8],
    pub output: &'a [u8],
    pub open: Option<FileOpenPolicy>,
    pub reads: &'a [PathImageRead<'a>],
    pub reader_close: Option<FileClosePolicy>,
    pub create: Option<PathWriterCreate>,
    pub writes: &'a [PathImageWrite],
    pub writer_close: Option<FileClosePolicy>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PathImageStage {
    ReadOpen,
    Read,
    ReaderClose,
    CreateNew,
    Write,
    WriterClose,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PathImageTransportStop {
    Returned(u8),
    SourceError(u8),
    TargetError { index: Option<usize>, code: u8 },
    Missing(PathImageStage),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PathImageInputTerminal {
    Eof,
    Error,
    TooLong,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PathImageOutputTerminal {
    Complete,
    Zero,
    Error,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PathImageOwner {
    None,
    Reader,
    WriterPrivate,
    Writer,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PathImageReply<T> {
    Reply(T),
    Missing(PathImageStage),
}

/// Decoder-authenticated snapshot of live initialized Buffer, NOT a host
/// address. The caller must separately prove raw syscall pointers correspond
/// exactly to this mapping and offset; uninitialized bytes are not evidence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PathImageBuffer<'a> {
    pub token: u64,
    pub base: u64,
    pub capacity: usize,
    pub initialized: &'a [u8],
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathImageReadRecord {
    pub offset: usize,
    pub requested: usize,
    pub probe: bool,
    pub data: Vec<u8>,
    pub terminal: Option<PathImageInputTerminal>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathImageWriteRecord {
    pub offset: usize,
    pub requested: Vec<u8>,
    pub reply: PathImageWrite,
    pub accepted: Vec<u8>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PathImagePrepareInput {
    pub words: [u64; 8],
    pub used: u64,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PathImagePrepared {
    pub code: [u64; 4],
    pub used: u64,
    pub total: u64,
    pub source_error: u8,
    pub target_error: u8,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PathImageWordRecord {
    pub index: usize,
    pub bits: u64,
    pub total: u64,
    pub source_error: u8,
    pub target_error: u8,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PathImageIdentity {
    pub inode: u64,
    pub major: u32,
    pub minor: u32,
}
/// Exact modeled metadata fields the decoder may write in its checked UAPI
/// stack window. No actual file or operating-system object is consulted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PathImageStatFields {
    pub mask: u32,
    pub mode: u16,
    pub ino: u64,
    pub major: u32,
    pub minor: u32,
}
impl From<StatFields> for PathImageStatFields {
    fn from(f: StatFields) -> Self {
        Self {
            mask: f.mask,
            mode: f.mode,
            ino: f.ino,
            major: f.major,
            minor: f.minor,
        }
    }
}
const READER_ID: PathImageIdentity = PathImageIdentity {
    inode: 73,
    major: 8,
    minor: 1,
};
const WRITER_ID: PathImageIdentity = PathImageIdentity {
    inode: 149,
    major: 8,
    minor: 1,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathImageTransportObservation {
    pub start: PathPairStartObservation,
    pub owner: PathImageOwner,
    pub reader_identity: Option<PathImageIdentity>,
    pub writer_identity: Option<PathImageIdentity>,
    pub reader_open: Option<FileOpenOutcome>,
    pub reader_descriptors: Vec<DescriptorEvent>,
    pub reader_retired: bool,
    pub writer_retired: bool,
    pub created: bool,
    pub create: Option<PathWriterCreate>,
    pub acquired: Vec<u8>,
    pub input_terminal: Option<PathImageInputTerminal>,
    pub input_offset_known: bool,
    pub reads: Vec<PathImageReadRecord>,
    pub reader_close: Option<FileClosePolicy>,
    pub prepare_input: Option<PathImagePrepareInput>,
    pub prepared: Option<PathImagePrepared>,
    pub words: Vec<PathImageWordRecord>,
    pub staged: Vec<u8>,
    pub writes: Vec<PathImageWriteRecord>,
    pub delivered: Vec<u8>,
    pub output_terminal: Option<PathImageOutputTerminal>,
    pub writer_close: Option<FileClosePolicy>,
    pub consumed_reads: usize,
    pub unused_reads: usize,
    pub consumed_writes: usize,
    pub unused_writes: usize,
    pub stop: PathImageTransportStop,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Phase {
    NeedValidation,
    ReaderOpening,
    ReaderReady,
    PendingRead,
    ReaderClosing,
    NeedPrepare,
    NeedWord,
    WriterOpening,
    WriterStat,
    WriterFilesystem,
    WriterRejectClose,
    WriterReturn,
    WriterReady,
    PendingWrite,
    WriterClosing,
    Stopped,
}
struct PendingRead {
    token: u64,
    base: u64,
    capacity: usize,
    prior: Vec<u8>,
    record: PathImageReadRecord,
    raw: i64,
}
struct PendingWrite {
    record: PathImageWriteRecord,
    raw: i64,
}

/// Raw existing-reader checks use Environment; writer create-new is a
/// disjoint state machine. Future decoder has to authenticate its inputs.
pub struct PathImageTransportLedger<'a> {
    policy: PathImageTransportPolicy<'a>,
    phase: Phase,
    start: PathPairStartObservation,
    owner: PathImageOwner,
    stop: Option<PathImageTransportStop>,
    paths: Option<((u64, u64), (u64, u64))>,
    reader: Option<Environment<'a>>,
    reader_path_bound: bool,
    reader_identity: Option<PathImageIdentity>,
    reader_open: Option<FileOpenOutcome>,
    reader_retired: bool,
    reader_close: Option<FileClosePolicy>,
    main: Option<(u64, u64)>,
    probe: Option<(u64, u64)>,
    acquired: Vec<u8>,
    input_terminal: Option<PathImageInputTerminal>,
    reads: Vec<PathImageReadRecord>,
    pending_read: Option<PendingRead>,
    prepare_input: Option<PathImagePrepareInput>,
    prepared: Option<PathImagePrepared>,
    words: Vec<PathImageWordRecord>,
    staged: Vec<u8>,
    writer_path_bound: bool,
    created: bool,
    create: Option<PathWriterCreate>,
    writer_identity: Option<PathImageIdentity>,
    writer_retired: bool,
    writer_close: Option<FileClosePolicy>,
    writer_buffer: Option<(u64, u64, usize)>,
    output_terminal: Option<PathImageOutputTerminal>,
    writes: Vec<PathImageWriteRecord>,
    delivered: Vec<u8>,
    pending_write: Option<PendingWrite>,
}
fn classify(argc: u64, input: &[u8], output: &[u8]) -> PathPairClassification {
    let valid = |p: &[u8]| {
        !p.is_empty() && p.len() <= 32 && !p.contains(&0) && std::str::from_utf8(p).is_ok()
    };
    if argc != 3 {
        return PathPairClassification::WrongArity;
    }
    if !valid(input) {
        return PathPairClassification::InvalidInput;
    }
    if !valid(output) {
        return PathPairClassification::InvalidOutput;
    }
    if input == output {
        PathPairClassification::SamePath
    } else {
        PathPairClassification::Distinct
    }
}
fn path_snapshot(bytes: &[u8]) -> ([u8; 32], u64) {
    let mut dst = [0; 32];
    let n = bytes.len().min(32);
    dst[..n].copy_from_slice(&bytes[..n]);
    (dst, bytes.len().min(33) as u64)
}
fn path_status(c: PathPairClassification) -> u8 {
    match c {
        PathPairClassification::WrongArity => 141,
        PathPairClassification::InvalidInput => 128,
        PathPairClassification::InvalidOutput => 129,
        PathPairClassification::SamePath => 130,
        PathPairClassification::Distinct => 0,
    }
}
fn overlaps(a: u64, an: usize, b: u64, bn: usize) -> bool {
    let Some(ae) = a.checked_add(an as u64) else {
        return true;
    };
    let Some(be) = b.checked_add(bn as u64) else {
        return true;
    };
    a < be && b < ae
}
fn valid_buffer(b: PathImageBuffer<'_>) -> bool {
    plain_token(b.token)
        && b.base != 0
        && b.base.checked_add(b.capacity as u64).is_some()
        && b.initialized.len() <= b.capacity
}
fn plain_token(t: u64) -> bool {
    t > 0 && t >> 62 == 0
}
impl<'a> PathImageTransportLedger<'a> {
    pub fn new(
        policy: PathImageTransportPolicy<'a>,
        start: PathPairStartObservation,
    ) -> Result<Self, String> {
        if policy.input.len() > 4096
            || policy.output.len() > 4096
            || policy.input.contains(&0)
            || policy.output.contains(&0)
            || policy.reads.len() > MAX_INPUT + 2
            || policy.writes.len() > 313
        {
            return err("path image synthetic policy outside bounded schedule");
        }
        let zero = [0; 32];
        let (input, input_len, output, output_len) = if policy.argc == 3 {
            let (a, n) = path_snapshot(policy.input);
            let (b, m) = path_snapshot(policy.output);
            (a, n, b, m)
        } else {
            (zero, 0, zero, 0)
        };
        let examined = |bytes: &[u8]| (bytes.len() + 1).min(33);
        let expected_examined = if policy.argc == 3 {
            (examined(policy.input), examined(policy.output))
        } else {
            (0, 0)
        };
        if (start.input_examined, start.output_examined) != expected_examined
            || start.instructions == 0
            || start.instructions > 4096
        {
            return err("startup examined extent or fuel differs");
        }
        if (
            start.argc_ok,
            start.input,
            start.input_len,
            start.output,
            start.output_len,
            start.reference_classification,
        ) != (
            policy.argc == 3,
            input,
            input_len,
            output,
            output_len,
            classify(policy.argc, policy.input, policy.output),
        ) {
            return err("actual startup path snapshot differs from synthetic original arguments");
        }
        Ok(Self {
            policy,
            phase: Phase::NeedValidation,
            start,
            owner: PathImageOwner::None,
            stop: None,
            paths: None,
            reader: None,
            reader_path_bound: false,
            reader_identity: None,
            reader_open: None,
            reader_retired: false,
            reader_close: None,
            main: None,
            probe: None,
            acquired: vec![],
            input_terminal: None,
            reads: vec![],
            pending_read: None,
            prepare_input: None,
            prepared: None,
            words: vec![],
            staged: vec![],
            writer_path_bound: false,
            created: false,
            create: None,
            writer_identity: None,
            writer_retired: false,
            writer_close: None,
            writer_buffer: None,
            output_terminal: None,
            writes: vec![],
            delivered: vec![],
            pending_write: None,
        })
    }
    fn require(&self, phase: Phase) -> Result<(), String> {
        if self.phase != phase {
            err("path image observer phase differs")
        } else {
            Ok(())
        }
    }
    fn stopped(&mut self, s: PathImageTransportStop) {
        self.stop = Some(s);
        self.phase = Phase::Stopped;
    }
    fn missing<T>(&mut self, s: PathImageStage) -> PathImageReply<T> {
        self.stopped(PathImageTransportStop::Missing(s));
        PathImageReply::Missing(s)
    }
    fn path_bound(&self, buf: PathImageBuffer<'_>, input: bool) -> Result<(), String> {
        let (it, ot) = self.paths.ok_or("path pair not validated")?;
        let (token, bytes) = if input {
            (it, self.policy.input)
        } else {
            (ot, self.policy.output)
        };
        if (buf.token, buf.base) != token
            || !valid_buffer(buf)
            || buf.initialized != bytes
            || buf.capacity != 32
        {
            return err("actual captured path buffer differs");
        }
        Ok(())
    }
    pub(super) fn prepare_ready(&self) -> bool {
        self.phase == Phase::NeedPrepare
    }
    pub(super) fn awaiting_validation(&self) -> bool {
        self.phase == Phase::NeedValidation
    }
    pub(super) fn acquired_bytes(&self) -> &[u8] {
        &self.acquired
    }
    pub(super) fn staged_bytes(&self) -> &[u8] {
        &self.staged
    }
    /// Actual driver path-validation result and owned path buffers. For
    /// rejected paths no open/create authority is established.
    pub fn validate_paths(
        &mut self,
        status: u8,
        input: Option<PathImageBuffer<'_>>,
        output: Option<PathImageBuffer<'_>>,
    ) -> Result<(), String> {
        self.require(Phase::NeedValidation)?;
        if status != path_status(self.start.reference_classification) {
            return err("actual path classification differs");
        }
        if status != 0 {
            self.stopped(PathImageTransportStop::Returned(status));
            return Ok(());
        }
        let a = input.ok_or("missing actual input path buffer")?;
        let b = output.ok_or("missing actual output path buffer")?;
        if !valid_buffer(a)
            || !valid_buffer(b)
            || a.token == b.token
            || overlaps(a.base, a.capacity, b.base, b.capacity)
        {
            return err("path buffers are not independent owners");
        }
        self.paths = Some(((a.token, a.base), (b.token, b.base)));
        self.path_bound(a, true)?;
        self.path_bound(b, false)?;
        self.phase = Phase::ReaderOpening;
        Ok(())
    }
    /// Exact reader-open helper call, before any raw openat.
    pub fn reader_path(&mut self, buf: PathImageBuffer<'_>) -> Result<(), String> {
        self.require(Phase::ReaderOpening)?;
        self.path_bound(buf, true)?;
        if self.reader_path_bound {
            return err("reader open repeated");
        }
        self.reader_path_bound = true;
        if let Some(open) = self.policy.open {
            self.reader = Some(Environment::new(FilePolicy {
                path: self.policy.input,
                open,
                read: None,
                close: self.policy.reader_close.unwrap_or(FileClosePolicy::Closed),
                allow_mmap_at_most: 0,
            })?);
        }
        Ok(())
    }
    /// Actual raw openat arguments; ordinary reader Environment's existing
    /// path/descriptor/identity phases remain unchanged. Writer mode only
    /// admits exact O_EXCL|O_CREAT flags and mode0600.
    pub fn openat(
        &mut self,
        dir: u64,
        path: &[u8],
        flags: u64,
        mode: u64,
    ) -> Result<PathImageReply<i64>, String> {
        if self.phase == Phase::ReaderOpening {
            if !self.reader_path_bound {
                return err("reader helper not bound");
            }
            if self.policy.open.is_none() {
                if dir != AT_FDCWD
                    || path != self.policy.input
                    || flags != READ_OPEN_FLAGS
                    || mode != 0
                {
                    return err("missing reader open boundary differs");
                }
                return Ok(self.missing(PathImageStage::ReadOpen));
            }
            let r = self
                .reader
                .as_mut()
                .ok_or("reader helper not bound")?
                .openat(dir, path, flags, mode)?;
            return Ok(PathImageReply::Reply(r as i64));
        }
        self.require(Phase::WriterOpening)?;
        if !self.writer_path_bound
            || dir != AT_FDCWD
            || path != self.policy.output
            || flags != CREATE_FLAGS
            || mode != 0o600
        {
            return err("writer create raw path, no-clobber flags or mode differs");
        }
        let Some(create) = self.policy.create else {
            return Ok(self.missing(PathImageStage::CreateNew));
        };
        self.create = Some(create);
        let ret = match create {
            PathWriterCreate::Created | PathWriterCreate::CreatedRejected(_) => {
                self.created = true;
                self.owner = PathImageOwner::WriterPrivate;
                self.writer_identity = Some(WRITER_ID);
                self.phase = Phase::WriterStat;
                WRITER as i64
            }
            PathWriterCreate::Exists => {
                self.phase = Phase::WriterReturn;
                EEXIST
            }
            PathWriterCreate::Denied => {
                self.phase = Phase::WriterReturn;
                ENOENT
            }
        };
        Ok(PathImageReply::Reply(ret))
    }
    /// Exact synthetic statx fields. Decoder must restrict metadata output
    /// to its own initialized, private 256-byte stack window.
    pub fn statx(
        &mut self,
        fd: u64,
        path: &[u8],
        flags: u64,
        mask: u64,
    ) -> Result<(u64, Option<PathImageStatFields>), String> {
        if self.phase == Phase::ReaderOpening {
            return self
                .reader
                .as_mut()
                .ok_or("reader helper not bound")?
                .statx(fd, path, flags, mask)
                .map(|(ret, fields)| (ret, fields.map(PathImageStatFields::from)));
        }
        self.require(Phase::WriterStat)?;
        if fd != WRITER || !path.is_empty() || flags != 0x1100 || mask != 0x101 {
            return err("writer statx arguments differ");
        }
        let mut fields = PathImageStatFields {
            mask: 0x101,
            mode: 0x8180,
            ino: WRITER_ID.inode,
            major: WRITER_ID.major,
            minor: WRITER_ID.minor,
        };
        match self.create {
            Some(PathWriterCreate::CreatedRejected(PathWriterReject::Stat)) => {
                self.phase = Phase::WriterRejectClose;
                return Ok((EIO as u64, None));
            }
            Some(PathWriterCreate::CreatedRejected(PathWriterReject::MissingMask)) => {
                fields.mask = 0;
                self.phase = Phase::WriterRejectClose;
            }
            Some(PathWriterCreate::CreatedRejected(PathWriterReject::NotRegular)) => {
                fields.mode = 0x41c0;
                self.phase = Phase::WriterRejectClose;
            }
            _ => self.phase = Phase::WriterFilesystem,
        }
        Ok((0, Some(fields)))
    }
    pub fn fstatfs(&mut self, fd: u64) -> Result<(u64, Option<u64>), String> {
        if self.phase == Phase::ReaderOpening {
            return self
                .reader
                .as_mut()
                .ok_or("reader helper not bound")?
                .fstatfs(fd);
        }
        self.require(Phase::WriterFilesystem)?;
        if fd != WRITER {
            return err("writer fstatfs descriptor differs");
        }
        match self.create {
            Some(PathWriterCreate::CreatedRejected(PathWriterReject::Filesystem)) => {
                self.phase = Phase::WriterRejectClose;
                Ok((EIO as u64, None))
            }
            Some(PathWriterCreate::CreatedRejected(PathWriterReject::UnsupportedFilesystem)) => {
                self.phase = Phase::WriterRejectClose;
                Ok((0, Some(0)))
            }
            Some(PathWriterCreate::Created) => {
                self.phase = Phase::WriterReturn;
                Ok((0, Some(0xef53)))
            }
            _ => err("writer create policy and statx phase disagree"),
        }
    }
    pub fn reader_open_return(&mut self, result: u64) -> Result<(), String> {
        self.require(Phase::ReaderOpening)?;
        let env = self.reader.as_ref().ok_or("reader absent")?;
        let observed = env.open.as_ref().ok_or("reader open not completed")?;
        if observed.path != self.policy.input {
            return err("captured reader path differs");
        }
        self.reader_open = Some(observed.outcome);
        match observed.outcome {
            FileOpenOutcome::Opened => {
                env.path_pair_reader_ready(READER)?;
                if result != READER_TOKEN {
                    return err("reader token not exact fresh disjoint identity");
                }
                self.reader_identity = Some(READER_ID);
                self.owner = PathImageOwner::Reader;
                self.phase = Phase::ReaderReady;
            }
            FileOpenOutcome::Denied(_) => {
                env.finish()?;
                if result != 1 {
                    return err("reader open denial status differs");
                }
                self.stopped(PathImageTransportStop::Returned(131));
            }
        }
        Ok(())
    }
    /// Actual raw close consumes its descriptor even on ordinary error.
    /// Missing reply stops before consuming it or fabricating cleanup.
    pub fn close_fd(&mut self, fd: u64) -> Result<PathImageReply<i64>, String> {
        if self.phase == Phase::ReaderOpening {
            let r = self
                .reader
                .as_mut()
                .ok_or("reader helper not bound")?
                .close(fd)?;
            return Ok(PathImageReply::Reply(r as i64));
        }
        if self.phase == Phase::ReaderClosing {
            if fd != READER || self.reader_retired {
                return err("reader close raw fd differs or is retired");
            }
            let Some(reply) = self.policy.reader_close else {
                return Ok(self.missing(PathImageStage::ReaderClose));
            };
            let r = self.reader.as_mut().ok_or("reader absent")?.close(fd)? as i64;
            if r != if reply == FileClosePolicy::Closed {
                0
            } else {
                EIO
            } {
                return err("reader close response differs");
            }
            self.reader_close = Some(reply);
            self.reader_retired = true;
            self.owner = PathImageOwner::None;
            return Ok(PathImageReply::Reply(r));
        }
        if !matches!(self.phase, Phase::WriterClosing | Phase::WriterRejectClose)
            || fd != WRITER
            || self.writer_retired
        {
            return err("writer close raw fd or phase differs");
        }
        let Some(reply) = self.policy.writer_close else {
            return Ok(self.missing(PathImageStage::WriterClose));
        };
        self.writer_close = Some(reply);
        self.writer_retired = true;
        self.owner = PathImageOwner::None;
        if self.phase == Phase::WriterRejectClose {
            self.phase = Phase::WriterReturn;
        }
        Ok(PathImageReply::Reply(if reply == FileClosePolicy::Closed {
            0
        } else {
            EIO
        }))
    }
    fn independent_buffer(&self, token: u64) -> bool {
        plain_token(token)
            && self
                .paths
                .is_some_and(|(a, b)| token != a.0 && token != b.0)
    }
    fn live_read_buffer(&self, b: PathImageBuffer<'_>) -> bool {
        valid_buffer(b)
            && self.independent_buffer(b.token)
            && self.paths.is_some_and(|(a, o)| {
                !overlaps(a.1, 32, b.base, b.capacity) && !overlaps(o.1, 32, b.base, b.capacity)
            })
    }
    /// Actual raw read request from descriptor and live mapped Buffer.
    /// Decoder writes only returned bytes at the authenticated append
    /// position, then read_return checks actual initialized prefix.
    pub fn read_request(
        &mut self,
        fd: u64,
        token: u64,
        buffer: PathImageBuffer<'_>,
        address: u64,
        requested: usize,
    ) -> Result<PathImageReply<(i64, Vec<u8>)>, String> {
        self.require(Phase::ReaderReady)?;
        self.reader
            .as_ref()
            .ok_or("reader absent")?
            .path_pair_reader_ready(fd)?;
        if token != READER_TOKEN
            || !self.live_read_buffer(buffer)
            || buffer.base.checked_add(buffer.initialized.len() as u64) != Some(address)
        {
            return err("read uses wrong file or buffer owner");
        }
        let offset = self.acquired.len();
        let probe = offset == MAX_INPUT;
        let wanted = if probe {
            1
        } else {
            (MAX_INPUT - offset).min(16)
        };
        if requested != wanted {
            return err("read request not exact positive bounded chunk");
        }
        if probe {
            if buffer.capacity != 1
                || !buffer.initialized.is_empty()
                || self.main.is_some_and(|m| {
                    m.0 == buffer.token || overlaps(m.1, MAX_INPUT, buffer.base, buffer.capacity)
                })
                || self.probe.is_some()
            {
                return err("overflow probe aliases prefix or repeats");
            }
            self.probe = Some((buffer.token, buffer.base));
        } else {
            if buffer.capacity != MAX_INPUT
                || buffer.initialized != self.acquired
                || self.main.is_some_and(|t| t != (buffer.token, buffer.base))
            {
                return err("read append buffer or prior initialized prefix differs");
            }
            self.main = Some((buffer.token, buffer.base));
        }
        let Some(reply) = self.policy.reads.get(self.reads.len()) else {
            return Ok(self.missing(PathImageStage::Read));
        };
        let (raw, data, terminal) = match reply {
            PathImageRead::Data(data) if !data.is_empty() && data.len() <= requested => (
                data.len() as i64,
                data.to_vec(),
                probe.then_some(PathImageInputTerminal::TooLong),
            ),
            PathImageRead::Data(_) => return err("malformed synthetic read count"),
            PathImageRead::Eof => (0, vec![], Some(PathImageInputTerminal::Eof)),
            PathImageRead::Error => (EIO, vec![], Some(PathImageInputTerminal::Error)),
        };
        self.pending_read = Some(PendingRead {
            token: buffer.token,
            base: buffer.base,
            capacity: buffer.capacity,
            prior: buffer.initialized.to_vec(),
            record: PathImageReadRecord {
                offset,
                requested,
                probe,
                data: data.clone(),
                terminal,
            },
            raw,
        });
        self.phase = Phase::PendingRead;
        Ok(PathImageReply::Reply((raw, data)))
    }
    pub fn read_return(&mut self, result: i64, after: PathImageBuffer<'_>) -> Result<(), String> {
        self.require(Phase::PendingRead)?;
        let p = self.pending_read.take().ok_or("read not pending")?;
        let mut expected = p.prior;
        expected.extend(&p.record.data);
        if !valid_buffer(after)
            || after.token != p.token
            || after.base != p.base
            || after.capacity != p.capacity
            || after.initialized != expected
            || result != if p.raw == EIO { -10 } else { p.raw }
        {
            return err("read helper result or actual initialized bytes differ");
        }
        if !p.record.probe {
            self.acquired.extend(&p.record.data);
        }
        self.input_terminal = p.record.terminal;
        self.reads.push(p.record);
        self.phase = if self.input_terminal.is_some() {
            Phase::ReaderClosing
        } else {
            Phase::ReaderReady
        };
        Ok(())
    }
    pub fn reader_close_return(&mut self, result: i64) -> Result<(), String> {
        self.require(Phase::ReaderClosing)?;
        let reply = self.reader_close.ok_or("reader raw close absent")?;
        self.reader.as_ref().ok_or("reader absent")?.finish()?;
        if !self.reader_retired
            || result
                != if reply == FileClosePolicy::Closed {
                    0
                } else {
                    -10
                }
        {
            return err("reader close helper return/retirement differs");
        }
        if reply == FileClosePolicy::Error {
            self.stopped(PathImageTransportStop::Returned(134));
        } else {
            match self.input_terminal.ok_or("no terminal read")? {
                PathImageInputTerminal::Error => {
                    self.stopped(PathImageTransportStop::Returned(132))
                }
                PathImageInputTerminal::TooLong => {
                    self.stopped(PathImageTransportStop::Returned(133))
                }
                PathImageInputTerminal::Eof => self.phase = Phase::NeedPrepare,
            }
        }
        Ok(())
    }
    /// Actual once-only prepare call boundary. The caller separately compares
    /// these actual prepared words with the verified source-bound reference.
    pub fn prepare(
        &mut self,
        input: [u64; 8],
        used: u64,
        p: PathImagePrepared,
    ) -> Result<(), String> {
        self.require(Phase::NeedPrepare)?;
        if self.owner != PathImageOwner::None || !self.reader_retired || self.prepared.is_some() {
            return err("compiler called before exact input retirement or repeated");
        }
        let mut bytes = [0; 64];
        bytes[..self.acquired.len()].copy_from_slice(&self.acquired);
        let expected = std::array::from_fn(|i| {
            u64::from_le_bytes(bytes[i * 8..i * 8 + 8].try_into().unwrap())
        });
        if input != expected || used != self.acquired.len() as u64 {
            return err("actual compiler input words differ from acquired prefix");
        }
        if p.source_error > 7 || p.target_error > 5 || (p.source_error != 0 && p.target_error != 0)
        {
            return err("incorrect compiler diagnostic namespace");
        }
        self.prepare_input = Some(PathImagePrepareInput { words: input, used });
        self.prepared = Some(p);
        if p.source_error != 0 || p.target_error != 0 {
            if p.code != [0; 4] || p.used != 0 || p.total != 0 {
                return err("failed prepare exposed active image");
            }
            self.stopped(if p.source_error != 0 {
                PathImageTransportStop::SourceError(p.source_error)
            } else {
                PathImageTransportStop::TargetError {
                    index: None,
                    code: p.target_error,
                }
            });
        } else {
            if !(4..=32).contains(&p.used)
                || !p.used.is_multiple_of(2)
                || p.total != 184 + 4 * p.used
                || p.total > MAX_OUTPUT as u64
            {
                return err("prepared image extent differs");
            }
            self.phase = Phase::NeedWord;
        }
        Ok(())
    }
    /// Observe all actual accessor returns on one immutable prepared value.
    /// No writer can be created before all 39 words have been observed.
    pub fn word(&mut self, p: PathImagePrepared, w: PathImageWordRecord) -> Result<(), String> {
        self.require(Phase::NeedWord)?;
        if self.prepared != Some(p) || w.index != self.words.len() || w.index >= WORDS {
            return err("prepared image mutated, reordered or recompiled");
        }
        if w.source_error != 0 || w.target_error > 6 {
            return err("unexpected accessor diagnostic");
        }
        self.words.push(w);
        if w.target_error != 0 {
            return err("word accessor error is a private driver protocol failure");
        }
        if w.total != p.total {
            return err("accessor total changed");
        }
        if w.index * 8 < p.total as usize {
            self.staged.extend(w.bits.to_le_bytes());
        } else if w.bits != 0 {
            return err("inactive accessor word not zero");
        }
        if self.words.len() == WORDS {
            if self.staged.len() != p.total as usize {
                return err("staged output extent mismatch");
            }
            self.phase = Phase::WriterOpening;
        }
        Ok(())
    }
    pub fn writer_path(&mut self, buf: PathImageBuffer<'_>) -> Result<(), String> {
        self.require(Phase::WriterOpening)?;
        self.path_bound(buf, false)?;
        if self.writer_path_bound {
            return err("writer create repeated");
        }
        self.writer_path_bound = true;
        Ok(())
    }
    pub fn writer_create_return(&mut self, result: u64) -> Result<(), String> {
        self.require(Phase::WriterReturn)?;
        match self.create.ok_or("create raw reply absent")? {
            PathWriterCreate::Created => {
                if result != WRITER_TOKEN
                    || self.owner != PathImageOwner::WriterPrivate
                    || self.writer_retired
                {
                    return err("writer not freshly published");
                }
                self.owner = PathImageOwner::Writer;
                self.phase = Phase::WriterReady;
            }
            PathWriterCreate::Exists | PathWriterCreate::Denied => {
                let exists = self.create == Some(PathWriterCreate::Exists);
                if result != if exists { 5 } else { 1 }
                    || self.created
                    || self.owner != PathImageOwner::None
                {
                    return err("failed create acquired writer");
                }
                self.stopped(PathImageTransportStop::Returned(if exists {
                    135
                } else {
                    136
                }));
            }
            PathWriterCreate::CreatedRejected(_) => {
                let close = self.writer_close.ok_or("created-rejected cleanup absent")?;
                if result
                    != if close == FileClosePolicy::Closed {
                        6
                    } else {
                        7
                    }
                    || !self.writer_retired
                    || !self.created
                    || self.owner != PathImageOwner::None
                {
                    return err("created-rejected writer retirement differs");
                }
                self.stopped(PathImageTransportStop::Returned(
                    if close == FileClosePolicy::Closed {
                        140
                    } else {
                        139
                    },
                ));
            }
        }
        Ok(())
    }
    /// Raw write request: the actual mapped source must remain the exact
    /// staged initialized bytes and same live token on every short retry.
    pub fn write_request(
        &mut self,
        fd: u64,
        token: u64,
        buffer: PathImageBuffer<'_>,
        start: usize,
        address: u64,
        requested: usize,
    ) -> Result<PathImageReply<i64>, String> {
        self.require(Phase::WriterReady)?;
        if fd != WRITER
            || token != WRITER_TOKEN
            || !self.independent_buffer(buffer.token)
            || self.main.is_some_and(|m| m.0 == buffer.token)
            || self.probe.is_some_and(|p| p.0 == buffer.token)
            || !valid_buffer(buffer)
            || buffer.base.checked_add(start as u64) != Some(address)
            || buffer.initialized != self.staged
            || buffer.capacity != MAX_OUTPUT
            || self
                .writer_buffer
                .is_some_and(|t| t != (buffer.token, buffer.base, buffer.capacity))
        {
            return err("writer descriptor, source owner or immutable bytes differ");
        }
        let offset = self.delivered.len();
        let wanted = (8 - offset % 8).min(
            self.staged
                .len()
                .checked_sub(offset)
                .ok_or("write offset beyond image")?,
        );
        if start != offset || requested != wanted || wanted == 0 {
            return err("writer request not exact acknowledged chunk suffix");
        }
        self.writer_buffer = Some((buffer.token, buffer.base, buffer.capacity));
        let Some(&reply) = self.policy.writes.get(self.writes.len()) else {
            return Ok(self.missing(PathImageStage::Write));
        };
        let raw = match reply {
            PathImageWrite::Progress(n) if (1..=wanted).contains(&n) => n as i64,
            PathImageWrite::Progress(_) => return err("malformed synthetic write count"),
            PathImageWrite::Zero => 0,
            PathImageWrite::Error => EIO,
        };
        let data = self.staged[offset..offset + wanted].to_vec();
        let accepted = data[..raw.max(0) as usize].to_vec();
        self.pending_write = Some(PendingWrite {
            record: PathImageWriteRecord {
                offset,
                requested: data,
                reply,
                accepted,
            },
            raw,
        });
        self.phase = Phase::PendingWrite;
        Ok(PathImageReply::Reply(raw))
    }
    pub fn write_return(&mut self, result: i64, after: PathImageBuffer<'_>) -> Result<(), String> {
        self.require(Phase::PendingWrite)?;
        let p = self.pending_write.take().ok_or("write not pending")?;
        if self.writer_buffer != Some((after.token, after.base, after.capacity))
            || after.initialized != self.staged
            || result != if p.raw == EIO { -10 } else { p.raw }
        {
            return err("writer helper result or source mutation differs");
        }
        self.delivered.extend(&p.record.accepted);
        self.output_terminal = match p.record.reply {
            PathImageWrite::Zero => Some(PathImageOutputTerminal::Zero),
            PathImageWrite::Error => Some(PathImageOutputTerminal::Error),
            PathImageWrite::Progress(_) => (self.delivered.len() == self.staged.len())
                .then_some(PathImageOutputTerminal::Complete),
        };
        self.writes.push(p.record);
        self.phase = if self.output_terminal.is_some() {
            Phase::WriterClosing
        } else {
            Phase::WriterReady
        };
        Ok(())
    }
    pub fn writer_close_return(&mut self, result: i64) -> Result<(), String> {
        self.require(Phase::WriterClosing)?;
        let close = self.writer_close.ok_or("writer raw close absent")?;
        if !self.writer_retired
            || result
                != if close == FileClosePolicy::Closed {
                    0
                } else {
                    -10
                }
        {
            return err("writer close helper result or retirement differs");
        }
        let status = if close == FileClosePolicy::Error {
            139
        } else {
            match self.output_terminal.ok_or("writer terminal absent")? {
                PathImageOutputTerminal::Complete => 0,
                PathImageOutputTerminal::Zero => 137,
                PathImageOutputTerminal::Error => 138,
            }
        };
        self.stopped(PathImageTransportStop::Returned(status));
        Ok(())
    }
    /// Actual exit argument (not only low eight bits) for completed execution,
    /// or no exit for an explicit missing-response stop.
    pub fn finish(self, actual_exit: Option<u64>) -> Result<PathImageTransportObservation, String> {
        let stop = self.stop.ok_or("transport has not stopped")?;
        let expected_exit = match stop {
            PathImageTransportStop::Returned(n) | PathImageTransportStop::SourceError(n) => {
                Some(u64::from(n))
            }
            PathImageTransportStop::TargetError { index: None, code } => Some(u64::from(64 + code)),
            PathImageTransportStop::TargetError { index: Some(_), .. } => {
                return err("accessor failure is not admitted");
            }
            PathImageTransportStop::Missing(_) => None,
        };
        if actual_exit != expected_exit {
            return err("path image full exit or missing-response stop differs");
        }
        if !matches!(stop, PathImageTransportStop::Missing(_)) && self.owner != PathImageOwner::None
        {
            return err("completed transport retains live file owner");
        }
        if !matches!(stop, PathImageTransportStop::Missing(_))
            && let Some(r) = &self.reader
        {
            r.finish()?;
        }
        let reader_descriptors = self
            .reader
            .as_ref()
            .map(|r| r.descriptors.clone())
            .unwrap_or_default();
        let consumed_reads = self.reads.len();
        let consumed_writes = self.writes.len();
        Ok(PathImageTransportObservation {
            start: self.start,
            owner: self.owner,
            reader_identity: self.reader_identity,
            writer_identity: self.writer_identity,
            reader_open: self.reader_open,
            reader_descriptors,
            reader_retired: self.reader_retired,
            writer_retired: self.writer_retired,
            created: self.created,
            create: self.create,
            acquired: self.acquired,
            input_terminal: self.input_terminal,
            input_offset_known: self.input_terminal != Some(PathImageInputTerminal::Error),
            reads: self.reads,
            reader_close: self.reader_close,
            prepare_input: self.prepare_input,
            prepared: self.prepared,
            words: self.words,
            staged: self.staged,
            writes: self.writes,
            delivered: self.delivered,
            output_terminal: self.output_terminal,
            writer_close: self.writer_close,
            consumed_reads,
            unused_reads: self.policy.reads.len() - consumed_reads,
            consumed_writes,
            unused_writes: self.policy.writes.len() - consumed_writes,
            stop,
        })
    }
}

// These tests drive the abstract transcript, not the CPU or host filesystem.
#[cfg(test)]
mod tests {
    use super::*;
    const INPUT: &[u8] = b"unit.rb";
    const OUTPUT: &[u8] = b"unit.elf";
    fn buffer(token: u64, capacity: usize, initialized: &[u8]) -> PathImageBuffer<'_> {
        PathImageBuffer {
            token,
            base: token * 4096,
            capacity,
            initialized,
        }
    }
    fn policy<'a>(
        reads: &'a [PathImageRead<'a>],
        writes: &'a [PathImageWrite],
    ) -> PathImageTransportPolicy<'a> {
        PathImageTransportPolicy {
            argc: 3,
            input: INPUT,
            output: OUTPUT,
            open: Some(FileOpenPolicy::Opened),
            reads,
            reader_close: Some(FileClosePolicy::Closed),
            create: Some(PathWriterCreate::Created),
            writes,
            writer_close: Some(FileClosePolicy::Closed),
        }
    }
    fn start(p: PathImageTransportPolicy<'_>) -> PathPairStartObservation {
        let (input, input_len) = path_snapshot(p.input);
        let (output, output_len) = path_snapshot(p.output);
        PathPairStartObservation {
            argc_ok: true,
            input,
            input_len,
            output,
            output_len,
            reference_classification: classify(p.argc, p.input, p.output),
            instructions: 40,
            input_examined: (p.input.len() + 1).min(33),
            output_examined: (p.output.len() + 1).min(33),
        }
    }
    fn ready<'a>(p: PathImageTransportPolicy<'a>) -> PathImageTransportLedger<'a> {
        let mut l = PathImageTransportLedger::new(p, start(p)).unwrap();
        l.validate_paths(0, Some(buffer(1, 32, INPUT)), Some(buffer(2, 32, OUTPUT)))
            .unwrap();
        l.reader_path(buffer(1, 32, INPUT)).unwrap();
        assert_eq!(
            l.openat(AT_FDCWD, INPUT, READ_OPEN_FLAGS, 0).unwrap(),
            PathImageReply::Reply(17)
        );
        assert_eq!(l.statx(17, b"", 0x1100, 0x101).unwrap().1.unwrap().ino, 73);
        l.fstatfs(17).unwrap();
        assert_eq!(
            l.openat(
                AT_FDCWD,
                b"/proc/self/fd",
                0o10000000 | 0o200000 | 0o2000000,
                0
            )
            .unwrap(),
            PathImageReply::Reply(31)
        );
        l.fstatfs(31).unwrap();
        assert_eq!(
            l.openat(31, b"17", 0o2000000 | 0o4000 | 0o400, 0).unwrap(),
            PathImageReply::Reply(42)
        );
        l.statx(42, b"", 0x1100, 0x101).unwrap();
        l.fstatfs(42).unwrap();
        l.close_fd(31).unwrap();
        l.close_fd(17).unwrap();
        l.reader_open_return(READER_TOKEN).unwrap();
        l
    }
    fn read_close(l: &mut PathImageTransportLedger<'_>) {
        assert_eq!(
            l.read_request(42, READER_TOKEN, buffer(3, 64, b""), 3 * 4096, 16)
                .unwrap(),
            PathImageReply::Reply((3, b"abc".to_vec()))
        );
        l.read_return(3, buffer(3, 64, b"abc")).unwrap();
        assert_eq!(
            l.read_request(42, READER_TOKEN, buffer(3, 64, b"abc"), 3 * 4096 + 3, 16)
                .unwrap(),
            PathImageReply::Reply((0, vec![]))
        );
        l.read_return(0, buffer(3, 64, b"abc")).unwrap();
        l.close_fd(42).unwrap();
        l.reader_close_return(0).unwrap();
    }
    fn prepared(l: &mut PathImageTransportLedger<'_>) -> Vec<u8> {
        let p = PathImagePrepared {
            code: [1, 2, 3, 4],
            used: 4,
            total: 200,
            source_error: 0,
            target_error: 0,
        };
        l.prepare([0x636261, 0, 0, 0, 0, 0, 0, 0], 3, p).unwrap();
        let mut expected = vec![];
        for i in 0..39 {
            let bits = if i < 25 { 10 + i as u64 } else { 0 };
            l.word(
                p,
                PathImageWordRecord {
                    index: i,
                    bits,
                    total: 200,
                    source_error: 0,
                    target_error: 0,
                },
            )
            .unwrap();
            if i < 25 {
                expected.extend(bits.to_le_bytes());
            }
        }
        expected
    }
    fn writer(l: &mut PathImageTransportLedger<'_>) {
        l.writer_path(buffer(2, 32, OUTPUT)).unwrap();
        assert_eq!(
            l.openat(AT_FDCWD, OUTPUT, CREATE_FLAGS, 0o600).unwrap(),
            PathImageReply::Reply(53)
        );
        assert_eq!(l.statx(53, b"", 0x1100, 0x101).unwrap().1.unwrap().ino, 149);
        l.fstatfs(53).unwrap();
        l.writer_create_return(WRITER_TOKEN).unwrap();
    }
    #[test]
    fn exact_short_write_and_consuming_close() {
        let p = policy(
            &[PathImageRead::Data(b"abc"), PathImageRead::Eof],
            &[
                PathImageWrite::Progress(3),
                PathImageWrite::Progress(5),
                PathImageWrite::Zero,
            ],
        );
        let mut l = ready(p);
        read_close(&mut l);
        let image = prepared(&mut l);
        writer(&mut l);
        let b = buffer(5, 312, &image);
        assert!(
            l.write_request(53, WRITER_TOKEN, b, 0, b.base + 1, 8)
                .is_err()
        );
        assert_eq!(
            l.write_request(53, WRITER_TOKEN, b, 0, b.base, 8).unwrap(),
            PathImageReply::Reply(3)
        );
        l.write_return(3, b).unwrap();
        assert!(
            l.write_request(53, WRITER_TOKEN, b, 3, b.base + 3, 8)
                .is_err()
        );
        assert_eq!(
            l.write_request(53, WRITER_TOKEN, b, 3, b.base + 3, 5)
                .unwrap(),
            PathImageReply::Reply(5)
        );
        l.write_return(5, b).unwrap();
        assert_eq!(
            l.write_request(53, WRITER_TOKEN, b, 8, b.base + 8, 8)
                .unwrap(),
            PathImageReply::Reply(0)
        );
        l.write_return(0, b).unwrap();
        assert!(
            l.write_request(53, WRITER_TOKEN, b, 8, b.base + 8, 8)
                .is_err()
        );
        l.close_fd(53).unwrap();
        l.writer_close_return(0).unwrap();
        let o = l.finish(Some(137)).unwrap();
        assert_eq!(o.delivered, image[..8]);
        assert_eq!(o.staged, image);
        assert_eq!(o.words.len(), 39);
        assert_ne!(o.reader_identity, o.writer_identity);
        assert!(o.reader_retired && o.writer_retired && o.created);
        assert_eq!(o.owner, PathImageOwner::None);
    }
    #[test]
    fn missing_response_preserves_exact_owner_and_no_fake_exit() {
        let p = policy(&[], &[]);
        let mut l = ready(p);
        assert!(
            l.read_request(42, READER_TOKEN, buffer(3, 64, b""), 3 * 4096 + 1, 16)
                .is_err()
        );
        assert_eq!(
            l.read_request(42, READER_TOKEN, buffer(3, 64, b""), 3 * 4096, 16)
                .unwrap(),
            PathImageReply::Missing(PathImageStage::Read)
        );
        let o = l.finish(None).unwrap();
        assert_eq!(o.owner, PathImageOwner::Reader);
        assert_eq!(
            o.stop,
            PathImageTransportStop::Missing(PathImageStage::Read)
        );
        assert!(o.acquired.is_empty() && o.prepared.is_none() && !o.created);

        let p = policy(&[PathImageRead::Data(b"abc"), PathImageRead::Eof], &[]);
        let mut l = ready(p);
        read_close(&mut l);
        let image = prepared(&mut l);
        writer(&mut l);
        let b = buffer(5, 312, &image);
        assert_eq!(
            l.write_request(53, WRITER_TOKEN, b, 0, b.base, 8).unwrap(),
            PathImageReply::Missing(PathImageStage::Write)
        );
        let o = l.finish(None).unwrap();
        assert_eq!(o.owner, PathImageOwner::Writer);
        assert!(o.created && o.delivered.is_empty() && !o.writer_retired);
    }
    #[test]
    fn failed_source_and_rejected_create_do_not_write() {
        let mut p = policy(&[PathImageRead::Data(b"abc"), PathImageRead::Eof], &[]);
        let mut l = ready(p);
        read_close(&mut l);
        let error = PathImagePrepared {
            code: [0; 4],
            used: 0,
            total: 0,
            source_error: 1,
            target_error: 0,
        };
        l.prepare([0x636261, 0, 0, 0, 0, 0, 0, 0], 3, error)
            .unwrap();
        assert!(l.writer_path(buffer(2, 32, OUTPUT)).is_err());
        let o = l.finish(Some(1)).unwrap();
        assert!(!o.created && o.words.is_empty() && o.writes.is_empty());

        p.create = Some(PathWriterCreate::CreatedRejected(
            PathWriterReject::NotRegular,
        ));
        p.writer_close = Some(FileClosePolicy::Error);
        let mut l = ready(p);
        read_close(&mut l);
        prepared(&mut l);
        l.writer_path(buffer(2, 32, OUTPUT)).unwrap();
        assert!(
            l.openat(AT_FDCWD, OUTPUT, CREATE_FLAGS | 0o1000, 0o600)
                .is_err()
        );
        l.openat(AT_FDCWD, OUTPUT, CREATE_FLAGS, 0o600).unwrap();
        l.statx(53, b"", 0x1100, 0x101).unwrap();
        assert_eq!(l.close_fd(53).unwrap(), PathImageReply::Reply(EIO));
        l.writer_create_return(7).unwrap();
        let o = l.finish(Some(139)).unwrap();
        assert!(o.created && o.writer_retired && o.writes.is_empty());
    }
}
