//! Independent finite transport model for a runtime path pair, with a
//! fallible compiler-supplied pure computation between closed input and
//! create-new output. No host files, descriptors or calls are performed.
//! The callback itself conveys no proof or native authority.

pub const MAX_INPUT: usize = 64;
pub const MAX_PATH: usize = 32;
pub const CHUNK: usize = 16;
pub const MAX_OUTPUT: usize = 16;
pub const MAX_READ_REPLIES: usize = MAX_INPUT + 2;
pub const MAX_WRITE_REPLIES: usize = MAX_OUTPUT + 1;
/// Explicit bounded transport mode; the legacy report route always selects
/// Report16. Separate verified source adapters select Buffer32 or Image312.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OutputCapacity {
    Report16,
    Buffer32,
    Image312,
}
impl OutputCapacity {
    pub const fn bytes(self) -> usize {
        match self {
            Self::Report16 => MAX_OUTPUT,
            Self::Buffer32 => 32,
            Self::Image312 => 312,
        }
    }
    fn request_end(self, offset: usize, len: usize) -> usize {
        match self {
            // Complete each eight-byte chunk, including retries of its
            // positively unaccepted suffix, before the next chunk.
            Self::Image312 => ((offset / 8 + 1) * 8).min(len),
            Self::Report16 | Self::Buffer32 => len,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReadOpen {
    Opened,
    Denied,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CreateNew {
    Created,
    Exists,
    Denied,
    /// Atomically created a new empty file, but post-open policy validation
    /// failed. No writer capability is published to the source. Its private
    /// cleanup is explicit and the created directory entry may remain.
    CreatedRejected,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Close {
    Closed,
    Error,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Read<'a> {
    Data(&'a [u8]),
    Eof,
    Error,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Write {
    Progress(usize),
    ZeroProgress,
    Error,
}

/// Missing replies are explicit; unused suffixes remain unobserved, never
/// converted into EOF or ordinary IO errors.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Schedule<'a> {
    pub input_path: &'a [u8],
    pub output_path: &'a [u8],
    pub open: Option<ReadOpen>,
    pub reads: &'a [Read<'a>],
    pub reader_close: Option<Close>,
    pub create: Option<CreateNew>,
    pub writes: &'a [Write],
    pub writer_close: Option<Close>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Owner {
    None,
    Reader,
    Writer,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Stage {
    ReadOpen,
    Read,
    ReaderClose,
    CreateNew,
    Write,
    WriterClose,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InputTerminal {
    Eof,
    Error,
    TooLong,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OutputTerminal {
    Complete,
    ZeroProgress,
    Error,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Transport {
    InvalidInputPath,
    InvalidOutputPath,
    SamePath,
    OpenDenied,
    ReadError,
    TooLong,
    ReaderCloseError,
    OutputExists,
    CreateDenied,
    CreateRejected,
    WriteZeroProgress,
    WriteError,
    WriterCloseError,
}

impl Transport {
    pub const fn code(self) -> u8 {
        match self {
            Self::InvalidInputPath => 128,
            Self::InvalidOutputPath => 129,
            Self::SamePath => 130,
            Self::OpenDenied => 131,
            Self::ReadError => 132,
            Self::TooLong => 133,
            Self::ReaderCloseError => 134,
            Self::OutputExists => 135,
            Self::CreateDenied => 136,
            Self::WriteZeroProgress => 137,
            Self::WriteError => 138,
            Self::WriterCloseError => 139,
            Self::CreateRejected => 140,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Completion<E> {
    Returned(u8),
    Transport(Transport),
    Missing(Stage),
    MalformedRead { requested: usize, actual: usize },
    MalformedWrite { requested: usize, actual: usize },
    Computation(E),
    InvalidApplicationStatus(u8),
    InvalidOutputExtent(usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rejected {
    InputBound,
    ReadScheduleBound,
    WriteScheduleBound,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReadEvent {
    pub offset: usize,
    pub requested: usize,
    pub probe: bool,
    pub data: Vec<u8>,
    pub terminal: Option<InputTerminal>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WriteEvent {
    pub offset: usize,
    pub requested: Vec<u8>,
    pub reply: Write,
    pub accepted: Vec<u8>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Report<E> {
    pub input_path: Vec<u8>,
    pub output_path: Vec<u8>,
    pub input_path_len: usize,
    pub output_path_len: usize,
    pub completion: Completion<E>,
    pub owner: Owner,
    pub reader_retired: bool,
    pub writer_retired: bool,
    pub open: Option<ReadOpen>,
    pub reads: Vec<ReadEvent>,
    pub reader_close: Option<Close>,
    pub input_terminal: Option<InputTerminal>,
    /// A read error may leave the physical offset unspecified.
    pub input_offset_known: bool,
    /// Exact initialized prefix acknowledged by completed reads. Probe
    /// overflow data is separately recorded in the read event.
    pub acquired: Vec<u8>,
    pub computation_attempted: bool,
    pub application_status: Option<u8>,
    pub proposed: Option<Vec<u8>>,
    pub create: Option<CreateNew>,
    /// True only when the environment acknowledged create-new. A later
    /// failure may leave this file and its positively accepted prefix.
    pub created: bool,
    pub writes: Vec<WriteEvent>,
    pub delivered: Vec<u8>,
    pub writer_close: Option<Close>,
    pub output_terminal: Option<OutputTerminal>,
    pub consumed_reads: usize,
    pub consumed_writes: usize,
}

fn path_valid(path: &[u8]) -> bool {
    !path.is_empty()
        && path.len() <= MAX_PATH
        && !path.contains(&0)
        && std::str::from_utf8(path).is_ok()
}

/// Runtime path bytes are only modeled data. Equality is lexical, not a
/// claim about physical aliases or confinement: create-new must deny an
/// existing destination regardless of the path spelling. A regular reader,
/// atomic no-clobber creation and acknowledged byte transfer are explicit
/// environmental assumptions, not facts about a real namespace.
pub fn observe<E>(
    input_limit: usize,
    schedule: Schedule<'_>,
    compute: impl FnOnce(&[u8]) -> Result<(u8, Vec<u8>), E>,
) -> Result<Report<E>, Rejected> {
    observe_with_capacity(input_limit, OutputCapacity::Report16, schedule, compute)
}

/// Shared transport, with a sealed explicit output capacity. Neither mode
/// permits output truncation: an excess is rejected before create-new.
pub fn observe_with_capacity<E>(
    input_limit: usize,
    capacity: OutputCapacity,
    schedule: Schedule<'_>,
    compute: impl FnOnce(&[u8]) -> Result<(u8, Vec<u8>), E>,
) -> Result<Report<E>, Rejected> {
    if input_limit > MAX_INPUT {
        return Err(Rejected::InputBound);
    }
    if schedule.reads.len() > MAX_READ_REPLIES {
        return Err(Rejected::ReadScheduleBound);
    }
    if schedule.writes.len() > capacity.bytes() + 1 {
        return Err(Rejected::WriteScheduleBound);
    }
    // Invalid long paths are not retained unboundedly. Keep only the
    // bounded witness prefix; path validation still checks the full input.
    let mut r = Report {
        input_path: schedule.input_path.iter().take(MAX_PATH).copied().collect(),
        output_path: schedule
            .output_path
            .iter()
            .take(MAX_PATH)
            .copied()
            .collect(),
        input_path_len: schedule.input_path.len(),
        output_path_len: schedule.output_path.len(),
        completion: Completion::Missing(Stage::ReadOpen),
        owner: Owner::None,
        reader_retired: false,
        writer_retired: false,
        open: None,
        reads: vec![],
        reader_close: None,
        input_terminal: None,
        input_offset_known: true,
        acquired: vec![],
        computation_attempted: false,
        application_status: None,
        proposed: None,
        create: None,
        created: false,
        writes: vec![],
        delivered: vec![],
        writer_close: None,
        output_terminal: None,
        consumed_reads: 0,
        consumed_writes: 0,
    };
    let invalid = if !path_valid(schedule.input_path) {
        Some(Transport::InvalidInputPath)
    } else if !path_valid(schedule.output_path) {
        Some(Transport::InvalidOutputPath)
    } else if schedule.input_path == schedule.output_path {
        Some(Transport::SamePath)
    } else {
        None
    };
    if let Some(reason) = invalid {
        r.completion = Completion::Transport(reason);
        return Ok(r);
    }
    let Some(open) = schedule.open else {
        return Ok(r);
    };
    r.open = Some(open);
    if open == ReadOpen::Denied {
        r.completion = Completion::Transport(Transport::OpenDenied);
        return Ok(r);
    }
    r.owner = Owner::Reader;
    loop {
        let offset = r.acquired.len();
        let probe = offset == input_limit;
        let requested = if probe {
            1
        } else {
            (input_limit - offset).min(CHUNK)
        };
        let Some(reply) = schedule.reads.get(r.consumed_reads) else {
            r.completion = Completion::Missing(Stage::Read);
            return Ok(r);
        };
        let (data, terminal) = match reply {
            Read::Data(bytes) if !bytes.is_empty() && bytes.len() <= requested => {
                if probe {
                    (*bytes, Some(InputTerminal::TooLong))
                } else {
                    r.acquired.extend_from_slice(bytes);
                    (*bytes, None)
                }
            }
            Read::Data(bytes) => {
                r.completion = Completion::MalformedRead {
                    requested,
                    actual: bytes.len(),
                };
                return Ok(r);
            }
            Read::Eof => (&[][..], Some(InputTerminal::Eof)),
            Read::Error => {
                r.input_offset_known = false;
                (&[][..], Some(InputTerminal::Error))
            }
        };
        r.consumed_reads += 1;
        r.reads.push(ReadEvent {
            offset,
            requested,
            probe,
            data: data.to_vec(),
            terminal,
        });
        if let Some(terminal) = terminal {
            r.input_terminal = Some(terminal);
            break;
        }
    }
    let Some(close) = schedule.reader_close else {
        r.completion = Completion::Missing(Stage::ReaderClose);
        return Ok(r);
    };
    r.reader_close = Some(close);
    r.reader_retired = true;
    r.owner = Owner::None;
    if close == Close::Error {
        r.completion = Completion::Transport(Transport::ReaderCloseError);
        return Ok(r);
    }
    match r.input_terminal {
        Some(InputTerminal::Error) => {
            r.completion = Completion::Transport(Transport::ReadError);
            return Ok(r);
        }
        Some(InputTerminal::TooLong) => {
            r.completion = Completion::Transport(Transport::TooLong);
            return Ok(r);
        }
        Some(InputTerminal::Eof) => {}
        None => unreachable!("only terminal read reaches close"),
    }

    // No live capability or incomplete acquisition crosses this boundary.
    // The source-bound adapter, not this transport, supplies actual output.
    r.computation_attempted = true;
    let (application_status, active) = match compute(&r.acquired) {
        Ok(value) => value,
        Err(error) => {
            r.completion = Completion::Computation(error);
            return Ok(r);
        }
    };
    if application_status > 127 {
        r.completion = Completion::InvalidApplicationStatus(application_status);
        return Ok(r);
    }
    r.application_status = Some(application_status);
    if active.len() > capacity.bytes() {
        r.completion = Completion::InvalidOutputExtent(active.len());
        return Ok(r);
    }
    r.proposed = Some(active);
    let Some(created) = schedule.create else {
        r.completion = Completion::Missing(Stage::CreateNew);
        return Ok(r);
    };
    r.create = Some(created);
    match created {
        CreateNew::Exists => {
            r.completion = Completion::Transport(Transport::OutputExists);
            return Ok(r);
        }
        CreateNew::Denied => {
            r.completion = Completion::Transport(Transport::CreateDenied);
            return Ok(r);
        }
        CreateNew::CreatedRejected => {
            r.created = true;
            r.owner = Owner::Writer;
            let Some(close) = schedule.writer_close else {
                r.completion = Completion::Missing(Stage::WriterClose);
                return Ok(r);
            };
            r.writer_close = Some(close);
            r.writer_retired = true;
            r.owner = Owner::None;
            r.completion = Completion::Transport(if close == Close::Error {
                Transport::WriterCloseError
            } else {
                Transport::CreateRejected
            });
            return Ok(r);
        }
        CreateNew::Created => {
            r.created = true;
            r.owner = Owner::Writer;
        }
    }
    let active = r.proposed.as_deref().expect("checked active output");
    loop {
        let offset = r.delivered.len();
        let requested = &active[offset..capacity.request_end(offset, active.len())];
        if requested.is_empty() {
            r.output_terminal = Some(OutputTerminal::Complete);
            break;
        }
        let Some(&reply) = schedule.writes.get(r.consumed_writes) else {
            r.completion = Completion::Missing(Stage::Write);
            return Ok(r);
        };
        let (n, terminal) = match reply {
            Write::Progress(n) if n > 0 && n <= requested.len() => (n, None),
            Write::Progress(n) => {
                r.completion = Completion::MalformedWrite {
                    requested: requested.len(),
                    actual: n,
                };
                return Ok(r);
            }
            Write::ZeroProgress => (0, Some(OutputTerminal::ZeroProgress)),
            Write::Error => (0, Some(OutputTerminal::Error)),
        };
        let accepted = &requested[..n];
        r.delivered.extend_from_slice(accepted);
        r.consumed_writes += 1;
        r.writes.push(WriteEvent {
            offset,
            requested: requested.to_vec(),
            reply,
            accepted: accepted.to_vec(),
        });
        if let Some(terminal) = terminal {
            r.output_terminal = Some(terminal);
            break;
        }
    }
    let Some(close) = schedule.writer_close else {
        r.completion = Completion::Missing(Stage::WriterClose);
        return Ok(r);
    };
    r.writer_close = Some(close);
    r.writer_retired = true;
    r.owner = Owner::None;
    // Keep the earlier write terminal and positively acknowledged prefix
    // even if closing reports a later error. No retry or cleanup rollback.
    r.completion = if close == Close::Error {
        Completion::Transport(Transport::WriterCloseError)
    } else {
        match r.output_terminal {
            Some(OutputTerminal::Complete) => Completion::Returned(application_status),
            Some(OutputTerminal::ZeroProgress) => {
                Completion::Transport(Transport::WriteZeroProgress)
            }
            Some(OutputTerminal::Error) => Completion::Transport(Transport::WriteError),
            None => unreachable!("only terminal write reaches close"),
        }
    };
    Ok(r)
}
