//! Deterministic ordinary responses for the one-byte stdio profile.
//! Never accesses a host file descriptor.
use crate::ElfObservation;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stdin {
    Byte(u8),
    Eof,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stdout {
    Success,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StdioPolicy {
    pub stdin: Stdin,
    pub stdout: Stdout,
    /// None prohibits mapping syscalls. Some means the bounded byte-buffer
    /// mmap profile with the specified largest allowed allocation.
    pub allow_mmap_at_most: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WriteObservation {
    pub byte: u8,
    pub outcome: Stdout,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElfStdioObservation {
    pub elf: ElfObservation,
    /// None means no read syscall was performed.
    pub stdin: Option<Stdin>,
    /// None means no write syscall was performed.
    pub stdout: Option<WriteObservation>,
}

impl ElfStdioObservation {
    /// Exactly the byte produced by a successful modeled write, otherwise none.
    pub fn stdout_byte(&self) -> Option<u8> {
        self.stdout
            .filter(|w| w.outcome == Stdout::Success)
            .map(|w| w.byte)
    }
}

pub(super) struct Environment {
    pub(super) policy: StdioPolicy,
    pub(super) read: Option<Stdin>,
    pub(super) write: Option<WriteObservation>,
}

// A representative closed-descriptor error. The runtime projects any
// negative result to one ordinary I/O error status.
const EBADF: u64 = (-9i64) as u64;

fn read_response(outcome: Stdin) -> (u64, Option<u8>) {
    match outcome {
        Stdin::Byte(byte) => (1, Some(byte)),
        Stdin::Eof => (0, None),
        Stdin::Error => (EBADF, None),
    }
}

impl Environment {
    pub(super) fn new(policy: StdioPolicy) -> Self {
        Self {
            policy,
            read: None,
            write: None,
        }
    }

    pub(super) fn read(&mut self) -> Result<(u64, Option<u8>), String> {
        if self.read.is_some() {
            return Err("repeated stdin operation outside one-byte profile".into());
        }
        let outcome = self.policy.stdin;
        self.read = Some(outcome);
        Ok(read_response(outcome))
    }

    pub(super) fn write(&mut self, byte: u8) -> Result<u64, String> {
        if self.write.is_some() {
            return Err("repeated stdout operation outside one-byte profile".into());
        }
        let outcome = self.policy.stdout;
        self.write = Some(WriteObservation { byte, outcome });
        Ok(match outcome {
            Stdout::Success => 1,
            Stdout::Error => EBADF,
        })
    }
}

pub const MAX_STREAM_READS: u64 = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamPolicy<'a> {
    /// Responses are borrowed and consumed only when a read is modeled.
    /// Additional responses beyond a program's normal exit are unused.
    pub reads: &'a [Stdin],
    pub max_reads: u64,
    pub allow_mmap_at_most: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElfStreamObservation {
    pub elf: ElfObservation,
    /// Exact sequence of modeled completed read requests, including EOF
    /// and error; never padded with synthetic EOF at schedule exhaustion.
    pub reads: Vec<Stdin>,
}

/// Abstract completed one-byte stdout responses for the separate line
/// report profile. Zero progress and error deliver no byte.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReportWriteReply {
    Success,
    ZeroProgress,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReportWriteObservation {
    pub byte: u8,
    pub reply: ReportWriteReply,
}

pub(super) struct ReportWrites<'a> {
    replies: &'a [ReportWriteReply],
    max_writes: usize,
    pub(super) events: Vec<ReportWriteObservation>,
}

impl ReportWrites<'_> {
    pub(super) fn write(&mut self, byte: u8) -> Result<u64, String> {
        if self.events.len() >= self.max_writes {
            return Err("report write bound exhausted (inconclusive)".into());
        }
        if self
            .events
            .last()
            .is_some_and(|e| e.reply != ReportWriteReply::Success)
        {
            return Err("report write after unsuccessful response".into());
        }
        let reply = *self
            .replies
            .get(self.events.len())
            .ok_or("report write schedule exhausted (inconclusive)")?;
        self.events.push(ReportWriteObservation { byte, reply });
        Ok(match reply {
            ReportWriteReply::Success => 1,
            ReportWriteReply::ZeroProgress => 0,
            ReportWriteReply::Error => EBADF,
        })
    }
}

pub(super) struct StreamEnvironment<'a> {
    policy: StreamPolicy<'a>,
    pub(super) allow_mapping: bool,
    pub(super) reads: Vec<Stdin>,
    pub(super) report: Option<ReportWrites<'a>>,
}
impl<'a> StreamEnvironment<'a> {
    pub(super) fn new(policy: StreamPolicy<'a>) -> Result<Self, String> {
        if policy.max_reads > MAX_STREAM_READS {
            return Err("stream read policy outside bounded profile".into());
        }
        Ok(Self {
            policy,
            allow_mapping: true,
            reads: Vec::new(),
            report: None,
        })
    }
    pub(super) fn new_line(reads: &'a [Stdin]) -> Result<Self, String> {
        let mut env = Self::new(StreamPolicy {
            reads,
            max_reads: 17,
            allow_mmap_at_most: 0,
        })?;
        env.allow_mapping = false;
        Ok(env)
    }
    pub(super) fn new_report(
        reads: &'a [Stdin],
        replies: &'a [ReportWriteReply],
    ) -> Result<Self, String> {
        let mut env = Self::new_line(reads)?;
        env.report = Some(ReportWrites {
            replies,
            max_writes: 16,
            events: Vec::new(),
        });
        Ok(env)
    }
    // Separate private repeated fixture policy; the existing public stream
    // and single-report constructors retain their original bounds.
    pub(super) fn new_repeated_report(reads: &'a [Stdin], replies: &'a [ReportWriteReply]) -> Self {
        Self {
            policy: StreamPolicy {
                reads,
                max_reads: 544,
                allow_mmap_at_most: 0,
            },
            allow_mapping: false,
            reads: Vec::new(),
            report: Some(ReportWrites {
                replies,
                max_writes: 512,
                events: Vec::new(),
            }),
        }
    }
    pub(super) fn read(&mut self) -> Result<(u64, Option<u8>), String> {
        let n = self.reads.len();
        if n as u64 >= self.policy.max_reads {
            return Err("stream read bound exhausted (inconclusive)".into());
        }
        let outcome = *self
            .policy
            .reads
            .get(n)
            .ok_or("stream read schedule exhausted (inconclusive)")?;
        self.reads.push(outcome);
        Ok(read_response(outcome))
    }
}
