//! Bounded abstract file environment for a trusted decoded File fixture.
//! No host filesystem, descriptors or pointers are used.
use crate::{ElfObservation, byte_memory::Memory};
#[path = "file_validator_io.rs"]
mod validator;
pub use validator::{
    ElfFileValidatorObservation, FileValidatorPolicy, FileValidatorRead,
    FileValidatorReadObservation, FileValidatorReadRole, FileValidatorResponseKind,
    MAX_VALIDATOR_BYTES,
};

pub(super) const MAX_PATH_BYTES: usize = 4095;
const AT_FDCWD: u64 = (-100i64) as u64;
const O_CLOEXEC: u64 = 0o2_000_000;
const O_PATH: u64 = 0o10_000_000;
const O_DIRECTORY: u64 = 0o200_000;
const O_NOFOLLOW: u64 = 0o400_000;
const O_NONBLOCK: u64 = 0o4_000;
const O_NOCTTY: u64 = 0o400;
const PROBE: u64 = 17;
const DIRECTORY: u64 = 31;
const READABLE: u64 = 42;
const EIO: u64 = (-5i64) as u64;
const ENOENT: u64 = (-2i64) as u64;
const STATX_TYPE_INO: u64 = 0x101;
const REGULAR_MODE: u16 = 0x8180;
const OTHER_MODE: u16 = 0x41c0;
const INO: u64 = 73;
const MAJOR: u32 = 8;
const MINOR: u32 = 1;
const REGULAR_FS: u64 = 0xef53;
const PROC_FS: u64 = 0x9fa0;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenFailure {
    ProbeOpen,
    ProbeStat,
    ProbeMissingMask,
    ProbeNotRegular,
    ProbeFilesystem,
    ProbeUnsupportedFilesystem,
    DirectoryOpen,
    DirectoryFilesystem,
    DirectoryWrongFilesystem,
    ReadableOpen,
    ReadableStat,
    ReadableMissingMask,
    ReadableNotRegular,
    ReadableIdentityMismatch,
    ReadableFilesystem,
    ReadableUnsupportedFilesystem,
    DirectoryClose,
    ProbeClose,
}

impl OpenFailure {
    pub const ALL: [Self; 18] = [
        Self::ProbeOpen,
        Self::ProbeStat,
        Self::ProbeMissingMask,
        Self::ProbeNotRegular,
        Self::ProbeFilesystem,
        Self::ProbeUnsupportedFilesystem,
        Self::DirectoryOpen,
        Self::DirectoryFilesystem,
        Self::DirectoryWrongFilesystem,
        Self::ReadableOpen,
        Self::ReadableStat,
        Self::ReadableMissingMask,
        Self::ReadableNotRegular,
        Self::ReadableIdentityMismatch,
        Self::ReadableFilesystem,
        Self::ReadableUnsupportedFilesystem,
        Self::DirectoryClose,
        Self::ProbeClose,
    ];
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileOpenPolicy {
    Opened,
    Deny(OpenFailure),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileReadPolicy {
    Data(u8),
    Eof,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileClosePolicy {
    Closed,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FilePolicy<'a> {
    /// Expected caller pathname, exactly as initialized in the source buffer.
    /// No path is ever passed to the host. A malformed expected path must
    /// produce no kernel-facing open attempt.
    pub path: &'a [u8],
    pub open: FileOpenPolicy,
    pub read: Option<FileReadPolicy>,
    pub close: FileClosePolicy,
    pub allow_mmap_at_most: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileOpenOutcome {
    Opened,
    Denied(OpenFailure),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileOpenObservation {
    pub path: Vec<u8>,
    pub outcome: FileOpenOutcome,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileReadObservation {
    pub requested: u64,
    pub actual: u64,
    pub response: FileReadPolicy,
    /// Relative position in the live abstract allocation, not host address.
    pub offset: u64,
    pub prefix_after: Vec<u8>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DescriptorRole {
    Probe,
    Directory,
    Readable,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DescriptorEvent {
    Acquired(DescriptorRole),
    Released { role: DescriptorRole, success: bool },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElfFileObservation {
    pub elf: ElfObservation,
    pub open: Option<FileOpenObservation>,
    pub read: Option<FileReadObservation>,
    pub close: Option<FileClosePolicy>,
    pub descriptors: Vec<DescriptorEvent>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    Initial,
    ProbeStat,
    ProbeFilesystem,
    DirectoryOpen,
    DirectoryFilesystem,
    ReadableOpen,
    ReadableStat,
    ReadableFilesystem,
    DirectoryClose,
    ProbeClose,
    Ready,
    Cleanup,
    Denied,
    Closed,
}

// Only the new composite watcher consumes this read-only phase summary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ValidatorOpenPhase {
    NotStarted,
    InProgress,
    Completed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct StatFields {
    pub mask: u32,
    pub mode: u16,
    pub ino: u64,
    pub major: u32,
    pub minor: u32,
}

pub(super) struct Environment<'a> {
    policy: FilePolicy<'a>,
    phase: Phase,
    live: [bool; 3],
    pub(super) open: Option<FileOpenObservation>,
    pub(super) read: Option<FileReadObservation>,
    pub(super) close: Option<FileClosePolicy>,
    pub(super) descriptors: Vec<DescriptorEvent>,
    validator: Option<validator::Validator<'a>>,
}

impl DescriptorRole {
    fn index(self) -> usize {
        match self {
            Self::Probe => 0,
            Self::Directory => 1,
            Self::Readable => 2,
        }
    }

    fn from_fd(fd: u64) -> Result<Self, String> {
        match fd {
            PROBE => Ok(Self::Probe),
            DIRECTORY => Ok(Self::Directory),
            READABLE => Ok(Self::Readable),
            _ => Err("unsupported file descriptor in isolated model".into()),
        }
    }
}

impl<'a> Environment<'a> {
    pub(super) fn new(policy: FilePolicy<'a>) -> Result<Self, String> {
        if policy.path.len() > MAX_PATH_BYTES {
            return Err("file model path budget exceeded (inconclusive)".into());
        }
        Ok(Self {
            policy,
            phase: Phase::Initial,
            live: [false; 3],
            open: None,
            read: None,
            close: None,
            descriptors: Vec::new(),
            validator: None,
        })
    }

    pub(super) fn new_validator(policy: FileValidatorPolicy<'a>) -> Result<Self, String> {
        let mut env = Self::new(FilePolicy {
            path: b"input.txt",
            open: policy.open,
            read: None,
            close: policy.close,
            allow_mmap_at_most: policy.allow_mmap_at_most,
        })?;
        env.validator = Some(validator::Validator::new(policy)?);
        Ok(env)
    }

    pub(super) fn is_validator(&self) -> bool {
        self.validator.is_some()
    }

    pub(super) fn validator_open_phase(&self) -> ValidatorOpenPhase {
        match self.phase {
            Phase::Initial => ValidatorOpenPhase::NotStarted,
            Phase::Ready | Phase::Denied | Phase::Closed => ValidatorOpenPhase::Completed,
            _ => ValidatorOpenPhase::InProgress,
        }
    }

    pub(super) fn validator_progress(
        &self,
    ) -> Result<(&[u8], bool, &[FileValidatorReadObservation]), String> {
        self.validator
            .as_ref()
            .map(validator::Validator::progress)
            .ok_or_else(|| "missing closed file validator progress".into())
    }

    pub(super) fn read_validator(
        &mut self,
        memory: &mut Memory,
        fd: u64,
        addr: u64,
        requested: u64,
    ) -> Result<u64, String> {
        self.require(fd, DescriptorRole::Readable)?;
        if self.phase != Phase::Ready
            || self.live[DescriptorRole::Probe.index()]
            || self.live[DescriptorRole::Directory.index()]
        {
            return Err("closed file validator read outside ready descriptor phase".into());
        }
        self.validator
            .as_mut()
            .ok_or("missing closed file validator policy")?
            .read(memory, addr, requested)
    }

    pub(super) fn finish_validator(
        self,
        elf: ElfObservation,
    ) -> Result<ElfFileValidatorObservation, String> {
        self.finish()?;
        let validator = self.validator.ok_or("missing file validator observation")?;
        let reads_consumed = validator.reads.len();
        let unused_reads = validator.unused_reads();
        Ok(ElfFileValidatorObservation {
            elf,
            open: self.open,
            reads: validator.reads,
            close: self.close,
            descriptors: self.descriptors,
            reads_consumed,
            unused_reads,
        })
    }

    /// Read-only state for the distinct implicit File source-effect watch.
    /// No current legacy admission or file-system model transition changes.
    pub(super) fn implicit_state(
        &self,
    ) -> Result<super::implicit_file_owner::DescriptorState, String> {
        use super::implicit_file_owner::{DescriptorState, FilePhase};
        if self.validator.is_some() {
            return Err("implicit File observer cannot reuse validator mode".into());
        }
        let phase = match self.phase {
            Phase::Initial => FilePhase::Initial,
            Phase::Ready => FilePhase::Ready,
            Phase::Denied => FilePhase::Denied,
            Phase::Closed => FilePhase::Closed,
            _ => FilePhase::InProgress,
        };
        Ok(DescriptorState {
            phase,
            live: self.live,
            open: self.open.clone(),
            read: self.read.clone(),
            close: self.close,
            events: self.descriptors.clone(),
        })
    }
    pub(super) fn implicit_missing_open(
        &self,
        dir: u64,
        path: &[u8],
        flags: u64,
        mode: u64,
    ) -> Result<(), String> {
        if self.validator.is_some()
            || self.phase != Phase::Initial
            || self.live.iter().any(|&v| v)
            || dir != AT_FDCWD
            || flags != (O_PATH | O_NOFOLLOW | O_CLOEXEC)
            || mode != 0
            || path.is_empty()
            || path.contains(&0)
            || path != self.policy.path
        {
            return Err("implicit missing open is not exact initial probe".into());
        }
        Ok(())
    }
    pub(super) fn implicit_readable(&self, fd: u64) -> Result<(), String> {
        if self.validator.is_some()
            || self.phase != Phase::Ready
            || self.live != [false, false, true]
        {
            return Err("implicit File runtime outside ready readable phase".into());
        }
        self.require(fd, DescriptorRole::Readable)
    }
    pub(super) fn pathname_limit(&self, dir: u64) -> Result<(usize, bool), String> {
        // true: private stack C string. false: file-backed read-only bytes.
        match (self.phase, dir) {
            (Phase::Initial, AT_FDCWD) => Ok((MAX_PATH_BYTES, true)),
            (Phase::DirectoryOpen, AT_FDCWD) => Ok((b"/proc/self/fd".len(), false)),
            (Phase::ReadableOpen, DIRECTORY) => Ok((20, true)),
            _ => Err("unsupported open phase or directory".into()),
        }
    }

    fn scripted(&self, stage: OpenFailure) -> bool {
        self.policy.open == FileOpenPolicy::Deny(stage)
    }

    fn fail(&mut self, stage: OpenFailure) {
        self.open = Some(FileOpenObservation {
            path: self.policy.path.to_vec(),
            outcome: FileOpenOutcome::Denied(stage),
        });
        self.phase = if self.live.iter().any(|&live| live) {
            Phase::Cleanup
        } else {
            Phase::Denied
        };
    }

    fn acquire(&mut self, role: DescriptorRole) -> Result<(), String> {
        let slot = &mut self.live[role.index()];
        if *slot {
            return Err("duplicate modeled descriptor".into());
        }
        *slot = true;
        self.descriptors.push(DescriptorEvent::Acquired(role));
        Ok(())
    }

    fn require(&self, fd: u64, role: DescriptorRole) -> Result<(), String> {
        if DescriptorRole::from_fd(fd)? != role || !self.live[role.index()] {
            return Err("wrong or retired descriptor role".into());
        }
        Ok(())
    }

    pub(super) fn openat(
        &mut self,
        dir: u64,
        path: &[u8],
        flags: u64,
        mode: u64,
    ) -> Result<u64, String> {
        if mode != 0 {
            return Err("unsupported open mode".into());
        }
        let (role, fd, failure, next) = match self.phase {
            Phase::Initial
                if dir == AT_FDCWD
                    && flags == (O_PATH | O_NOFOLLOW | O_CLOEXEC)
                    && !path.is_empty()
                    && !path.contains(&0)
                    && path == self.policy.path =>
            {
                (
                    DescriptorRole::Probe,
                    PROBE,
                    OpenFailure::ProbeOpen,
                    Phase::ProbeStat,
                )
            }
            Phase::DirectoryOpen
                if dir == AT_FDCWD
                    && flags == (O_PATH | O_DIRECTORY | O_CLOEXEC)
                    && path == b"/proc/self/fd" =>
            {
                (
                    DescriptorRole::Directory,
                    DIRECTORY,
                    OpenFailure::DirectoryOpen,
                    Phase::DirectoryFilesystem,
                )
            }
            Phase::ReadableOpen
                if dir == DIRECTORY
                    && flags == (O_CLOEXEC | O_NONBLOCK | O_NOCTTY)
                    && path == PROBE.to_string().as_bytes() =>
            {
                self.require(dir, DescriptorRole::Directory)?;
                self.require(PROBE, DescriptorRole::Probe)?;
                (
                    DescriptorRole::Readable,
                    READABLE,
                    OpenFailure::ReadableOpen,
                    Phase::ReadableStat,
                )
            }
            _ => return Err("unsupported open path, flags or phase".into()),
        };
        if self.scripted(failure) {
            self.fail(failure);
            return Ok(ENOENT);
        }
        self.acquire(role)?;
        self.phase = next;
        Ok(fd)
    }

    pub(super) fn statx(
        &mut self,
        fd: u64,
        path: &[u8],
        flags: u64,
        mask: u64,
    ) -> Result<(u64, Option<StatFields>), String> {
        if !path.is_empty() || flags != 0x1100 || mask != STATX_TYPE_INO {
            return Err("unsupported statx arguments".into());
        }
        let (role, fail, missing, nonregular, next) = match self.phase {
            Phase::ProbeStat => (
                DescriptorRole::Probe,
                OpenFailure::ProbeStat,
                OpenFailure::ProbeMissingMask,
                OpenFailure::ProbeNotRegular,
                Phase::ProbeFilesystem,
            ),
            Phase::ReadableStat => (
                DescriptorRole::Readable,
                OpenFailure::ReadableStat,
                OpenFailure::ReadableMissingMask,
                OpenFailure::ReadableNotRegular,
                Phase::ReadableFilesystem,
            ),
            _ => return Err("unsupported statx phase".into()),
        };
        self.require(fd, role)?;
        if self.scripted(fail) {
            self.fail(fail);
            return Ok((EIO, None));
        }
        let mut fields = StatFields {
            mask: STATX_TYPE_INO as u32,
            mode: REGULAR_MODE,
            ino: INO,
            major: MAJOR,
            minor: MINOR,
        };
        if self.scripted(missing) {
            fields.mask = 0;
            self.fail(missing);
        } else if self.scripted(nonregular) {
            fields.mode = OTHER_MODE;
            self.fail(nonregular);
        } else if role == DescriptorRole::Readable
            && self.scripted(OpenFailure::ReadableIdentityMismatch)
        {
            fields.ino += 1;
            self.fail(OpenFailure::ReadableIdentityMismatch);
        } else {
            self.phase = next;
        }
        Ok((0, Some(fields)))
    }

    pub(super) fn fstatfs(&mut self, fd: u64) -> Result<(u64, Option<u64>), String> {
        let (role, fail, wrong, value, next) = match self.phase {
            Phase::ProbeFilesystem => (
                DescriptorRole::Probe,
                OpenFailure::ProbeFilesystem,
                OpenFailure::ProbeUnsupportedFilesystem,
                REGULAR_FS,
                Phase::DirectoryOpen,
            ),
            Phase::DirectoryFilesystem => (
                DescriptorRole::Directory,
                OpenFailure::DirectoryFilesystem,
                OpenFailure::DirectoryWrongFilesystem,
                PROC_FS,
                Phase::ReadableOpen,
            ),
            Phase::ReadableFilesystem => (
                DescriptorRole::Readable,
                OpenFailure::ReadableFilesystem,
                OpenFailure::ReadableUnsupportedFilesystem,
                REGULAR_FS,
                Phase::DirectoryClose,
            ),
            _ => return Err("unsupported fstatfs phase".into()),
        };
        self.require(fd, role)?;
        if self.scripted(fail) {
            self.fail(fail);
            Ok((EIO, None))
        } else if self.scripted(wrong) {
            self.fail(wrong);
            Ok((0, Some(0)))
        } else {
            self.phase = next;
            Ok((0, Some(value)))
        }
    }

    // New private transport observer only: assert the raw readable
    // descriptor is the sole live reader role, without adding any syscall.
    pub(super) fn path_pair_reader_ready(&self, fd: u64) -> Result<(), String> {
        self.require(fd, DescriptorRole::Readable)?;
        if self.phase != Phase::Ready
            || self.live[DescriptorRole::Probe.index()]
            || self.live[DescriptorRole::Directory.index()]
        {
            return Err("path pair reader not exclusively ready".into());
        }
        Ok(())
    }
    pub(super) fn close(&mut self, fd: u64) -> Result<u64, String> {
        let role = DescriptorRole::from_fd(fd)?;
        self.require(fd, role)?;
        let failure = match (self.phase, role) {
            (Phase::DirectoryClose, DescriptorRole::Directory) => self
                .scripted(OpenFailure::DirectoryClose)
                .then_some(OpenFailure::DirectoryClose),
            (Phase::ProbeClose, DescriptorRole::Probe) => self
                .scripted(OpenFailure::ProbeClose)
                .then_some(OpenFailure::ProbeClose),
            (Phase::Ready, DescriptorRole::Readable) | (Phase::Cleanup, _) => None,
            _ => return Err("unsupported close role or phase".into()),
        };
        let success = failure.is_none()
            && !(self.phase == Phase::Ready && self.policy.close == FileClosePolicy::Error);
        self.live[role.index()] = false; // Linux ordinary close error also consumes
        self.descriptors
            .push(DescriptorEvent::Released { role, success });
        if let Some(stage) = failure {
            self.fail(stage);
        } else {
            match self.phase {
                Phase::DirectoryClose => self.phase = Phase::ProbeClose,
                Phase::ProbeClose => {
                    self.phase = Phase::Ready;
                    self.open = Some(FileOpenObservation {
                        path: self.policy.path.to_vec(),
                        outcome: FileOpenOutcome::Opened,
                    });
                }
                Phase::Ready => {
                    self.close = Some(self.policy.close);
                    self.phase = Phase::Closed;
                }
                Phase::Cleanup if !self.live.iter().any(|&live| live) => self.phase = Phase::Denied,
                _ => {}
            }
        }
        Ok(if success { 0 } else { EIO })
    }

    pub(super) fn read(
        &mut self,
        fd: u64,
        requested: u64,
        offset: u64,
        mut prefix: Vec<u8>,
    ) -> Result<(u64, Option<u8>), String> {
        self.require(fd, DescriptorRole::Readable)?;
        if self.phase != Phase::Ready
            || requested != 1
            || self.validator.is_some()
            || self.read.is_some()
            || offset != prefix.len() as u64
        {
            return Err("unsupported bounded file read".into());
        }
        let response = self
            .policy
            .read
            .ok_or("file read response missing (inconclusive)")?;
        let (value, stored, actual) = match response {
            FileReadPolicy::Data(byte) => {
                prefix
                    .try_reserve_exact(1)
                    .map_err(|_| "file observation budget exceeded (inconclusive)")?;
                prefix.push(byte);
                (1, Some(byte), 1)
            }
            FileReadPolicy::Eof => (0, None, 0),
            FileReadPolicy::Error => (EIO, None, 0),
        };
        self.read = Some(FileReadObservation {
            requested,
            actual,
            response,
            offset,
            prefix_after: prefix,
        });
        Ok((value, stored))
    }

    pub(super) fn finish(&self) -> Result<(), String> {
        if let Some(validator) = &self.validator {
            validator.finish()?;
        }
        if self.live.iter().any(|&live| live)
            || !matches!(self.phase, Phase::Initial | Phase::Denied | Phase::Closed)
        {
            return Err("file profile ended with live or incomplete descriptor state".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn policy(
        open: FileOpenPolicy,
        read: Option<FileReadPolicy>,
        close: FileClosePolicy,
    ) -> FilePolicy<'static> {
        FilePolicy {
            path: b"abstract",
            open,
            read,
            close,
            allow_mmap_at_most: 8,
        }
    }

    fn drive_open(env: &mut Environment<'_>) {
        // Test driver checks only abstract replies and never opens anything.
        let path = env.policy.path;
        for stage in 0..10 {
            match stage {
                0 => {
                    env.openat(AT_FDCWD, path, O_PATH | O_CLOEXEC | O_NOFOLLOW, 0)
                        .unwrap();
                }
                1 => {
                    env.statx(PROBE, b"", 0x1100, 0x101).unwrap();
                }
                2 => {
                    env.fstatfs(PROBE).unwrap();
                }
                3 => {
                    env.openat(
                        AT_FDCWD,
                        b"/proc/self/fd",
                        O_PATH | O_DIRECTORY | O_CLOEXEC,
                        0,
                    )
                    .unwrap();
                }
                4 => {
                    env.fstatfs(DIRECTORY).unwrap();
                }
                5 => {
                    env.openat(DIRECTORY, b"17", O_CLOEXEC | O_NONBLOCK | O_NOCTTY, 0)
                        .unwrap();
                }
                6 => {
                    env.statx(READABLE, b"", 0x1100, 0x101).unwrap();
                }
                7 => {
                    env.fstatfs(READABLE).unwrap();
                }
                8 => {
                    env.close(DIRECTORY).unwrap();
                }
                9 => {
                    env.close(PROBE).unwrap();
                }
                _ => unreachable!(),
            }
            if matches!(env.phase, Phase::Denied | Phase::Cleanup) {
                for (idx, fd) in [(2, READABLE), (1, DIRECTORY), (0, PROBE)] {
                    if env.live[idx] {
                        assert_eq!(env.close(fd), Ok(0));
                    }
                }
                break;
            }
        }
    }

    #[test]
    fn composite_open_phase_waits_for_failed_open_cleanup() {
        let mut env = Environment::new_validator(FileValidatorPolicy {
            max_bytes: 1,
            open: FileOpenPolicy::Deny(OpenFailure::ProbeStat),
            reads: &[],
            close: FileClosePolicy::Closed,
            allow_mmap_at_most: 64,
        })
        .unwrap();
        assert_eq!(env.validator_open_phase(), ValidatorOpenPhase::NotStarted);
        assert_eq!(
            env.openat(AT_FDCWD, b"input.txt", O_PATH | O_NOFOLLOW | O_CLOEXEC, 0),
            Ok(PROBE)
        );
        assert_eq!(env.validator_open_phase(), ValidatorOpenPhase::InProgress);
        assert_eq!(
            env.statx(PROBE, b"", 0x1100, STATX_TYPE_INO),
            Ok((EIO, None))
        );
        // A denial observation exists before the descriptor is consumed.
        assert!(env.open.is_some());
        assert_eq!(env.validator_open_phase(), ValidatorOpenPhase::InProgress);
        assert!(env.finish().is_err());
        assert_eq!(env.close(PROBE), Ok(0));
        assert_eq!(env.validator_open_phase(), ValidatorOpenPhase::Completed);
        env.finish().unwrap();
    }

    #[test]
    fn all_abstract_open_denials_retire_every_acquired_role_exactly_once() {
        for failure in OpenFailure::ALL {
            let mut env = Environment::new(policy(
                FileOpenPolicy::Deny(failure),
                None,
                FileClosePolicy::Closed,
            ))
            .unwrap();
            drive_open(&mut env);
            assert_eq!(env.open.as_ref().unwrap().path, b"abstract");
            assert_eq!(
                env.open.as_ref().unwrap().outcome,
                FileOpenOutcome::Denied(failure)
            );
            env.finish().unwrap();
            assert!(env.close.is_none());
            assert!(env.read.is_none());
            for role in [
                DescriptorRole::Probe,
                DescriptorRole::Directory,
                DescriptorRole::Readable,
            ] {
                let acquired = env
                    .descriptors
                    .iter()
                    .filter(|e| **e == DescriptorEvent::Acquired(role))
                    .count();
                let released = env
                    .descriptors
                    .iter()
                    .filter(|e| matches!(e, DescriptorEvent::Released {role: r, ..} if *r==role))
                    .count();
                assert_eq!(acquired, released);
                assert!(acquired <= 1);
            }
        }
    }

    #[test]
    fn every_read_response_and_both_close_results_are_exact() {
        for response in (0..=u8::MAX)
            .map(FileReadPolicy::Data)
            .chain([FileReadPolicy::Eof, FileReadPolicy::Error])
        {
            for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
                let mut env =
                    Environment::new(policy(FileOpenPolicy::Opened, Some(response), close))
                        .unwrap();
                drive_open(&mut env);
                assert_eq!(env.phase, Phase::Ready);
                assert_eq!(env.open.as_ref().unwrap().outcome, FileOpenOutcome::Opened);
                assert!(env.finish().is_err());
                let (ret, stored) = env.read(READABLE, 1, 1, vec![77]).unwrap();
                let read = env.read.as_ref().unwrap();
                match response {
                    FileReadPolicy::Data(byte) => {
                        assert_eq!((ret, stored, read.actual), (1, Some(byte), 1));
                        assert_eq!(read.prefix_after, &[77, byte]);
                    }
                    FileReadPolicy::Eof => {
                        assert_eq!((ret, stored, read.actual), (0, None, 0));
                        assert_eq!(read.prefix_after, &[77]);
                    }
                    FileReadPolicy::Error => {
                        assert_eq!((ret, stored, read.actual), (EIO, None, 0));
                        assert_eq!(read.prefix_after, &[77]);
                    }
                }
                assert!(env.read(READABLE, 1, 0, vec![]).is_err());
                assert_eq!(
                    env.close(READABLE).unwrap(),
                    if close == FileClosePolicy::Closed {
                        0
                    } else {
                        EIO
                    }
                );
                assert_eq!(env.close, Some(close));
                assert!(env.close(READABLE).is_err());
                env.finish().unwrap();
            }
        }
    }

    #[test]
    fn validator_policy_only_uses_fixed_path_and_live_readable_role() {
        let validator_policy = FileValidatorPolicy {
            max_bytes: 1,
            open: FileOpenPolicy::Opened,
            reads: &[FileValidatorRead::Data(&[42]), FileValidatorRead::Eof],
            close: FileClosePolicy::Error,
            allow_mmap_at_most: 4096,
        };
        let mut env = Environment::new_validator(validator_policy).unwrap();
        let mut memory = Memory::new(4096).unwrap();
        let main = memory.map([0, 1, 3, 0x22, u64::MAX, 0]).unwrap();
        let probe = memory.map([0, 1, 3, 0x22, u64::MAX, 0]).unwrap();
        assert!(
            env.openat(AT_FDCWD, b"other", O_PATH | O_CLOEXEC | O_NOFOLLOW, 0)
                .is_err()
        );
        assert!(env.read_validator(&mut memory, READABLE, main, 1).is_err());
        drive_open(&mut env);
        assert_eq!(env.open.as_ref().unwrap().path, b"input.txt");
        assert!(env.read_validator(&mut memory, PROBE, main, 1).is_err());
        assert!(env.read(READABLE, 1, 0, vec![]).is_err());
        assert_eq!(env.read_validator(&mut memory, READABLE, main, 1), Ok(1));
        assert!(env.finish().is_err());
        assert_eq!(env.read_validator(&mut memory, READABLE, probe, 1), Ok(0));
        assert_eq!(env.close(READABLE), Ok(EIO));
        assert!(env.read_validator(&mut memory, READABLE, probe, 1).is_err());
        env.finish().unwrap();
        let mut single = Environment::new(policy(
            FileOpenPolicy::Opened,
            Some(FileReadPolicy::Eof),
            FileClosePolicy::Closed,
        ))
        .unwrap();
        drive_open(&mut single);
        assert!(
            single
                .read_validator(&mut memory, READABLE, probe, 1)
                .is_err()
        );
        assert_eq!(single.read(READABLE, 1, 0, vec![]), Ok((0, None)));
        single.close(READABLE).unwrap();
        single.finish().unwrap();
    }

    #[test]
    fn malformed_arguments_or_unknown_replies_fail_closed_not_ordinary_denial() {
        let mut env = Environment::new(policy(
            FileOpenPolicy::Opened,
            None,
            FileClosePolicy::Closed,
        ))
        .unwrap();
        assert!(
            env.openat(AT_FDCWD, b"other", O_PATH | O_CLOEXEC | O_NOFOLLOW, 0)
                .is_err()
        );
        assert!(
            env.openat(AT_FDCWD, b"abstract", O_PATH | O_CLOEXEC, 0)
                .is_err()
        );
        assert!(
            env.openat(AT_FDCWD, b"abstract", O_PATH | O_CLOEXEC | O_NOFOLLOW, 1)
                .is_err()
        );
        assert!(env.statx(PROBE, b"", 0x1100, 0x101).is_err());
        assert!(env.close(0).is_err());
        assert!(env.descriptors.is_empty());
        drive_open(&mut env);
        assert!(env.read(PROBE, 1, 0, vec![]).is_err());
        assert!(env.read(READABLE, 2, 0, vec![]).is_err());
        assert!(env.read(READABLE, 1, 1, vec![]).is_err());
        assert!(env.read(READABLE, 1, 0, vec![]).is_err());
        assert!(env.read.is_none());
        assert!(env.finish().is_err());
        env.close(READABLE).unwrap();
        env.finish().unwrap();
    }
}
