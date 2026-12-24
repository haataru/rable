//! Hosted, synchronous capabilities for ordinary local files.
//!
//! The caller selects trusted paths in a stable namespace. The regular-file
//! checks are deliberately not a confinement or adversarial path-race defense.
//! The Rust host and operating system remain trusted. This module does not add
//! any source-level operations or native Rable imports.
use std::{
    fs::{self, File, OpenOptions},
    io::{self, Read, Write},
    num::NonZeroUsize,
    path::Path,
};

/// Includes room for a trailing NUL in a future native path transport.
pub const MAX_PATH_BYTES: usize = 4095;
/// Maximum request per operation, independent of file size.
pub const MAX_TRANSFER_BYTES: usize = 64 * 1024;
/// No unbounded retry loop, even if a writer repeatedly makes short progress.
pub const MAX_WRITE_ATTEMPTS: usize = 64;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FileError {
    EmptyPath,
    PathTooLong,
    InvalidPathUtf8,
    EmbeddedNul,
    NotRegularFile,
    TransferTooLarge,
    AllocationFailed,
    InvalidAttemptBudget,
    AttemptBudgetExhausted,
    WriteZero,
    /// The host provider returned more bytes than requested.
    InvalidHostCount,
    Os {
        kind: io::ErrorKind,
        code: Option<i32>,
    },
}

impl From<io::Error> for FileError {
    fn from(error: io::Error) -> Self {
        Self::Os {
            kind: error.kind(),
            code: error.raw_os_error(),
        }
    }
}

fn checked_path(bytes: &[u8]) -> Result<&Path, FileError> {
    if bytes.is_empty() {
        return Err(FileError::EmptyPath);
    }
    if bytes.len() > MAX_PATH_BYTES {
        return Err(FileError::PathTooLong);
    }
    if bytes.contains(&0) {
        return Err(FileError::EmbeddedNul);
    }
    let text = std::str::from_utf8(bytes).map_err(|_| FileError::InvalidPathUtf8)?;
    Ok(Path::new(text))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[must_use]
pub enum ReadOutcome {
    /// No operation was issued. Not an EOF claim.
    EmptyRequest,
    /// A nonempty read returned zero bytes at the current file position.
    Eof,
    /// Exactly this prefix was transferred; may be smaller than the request.
    Bytes(NonZeroUsize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[must_use]
pub enum WriteOutcome {
    EmptyRequest,
    /// Exactly this prefix was transferred; may be smaller than the request.
    Bytes(NonZeroUsize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WriteFailure {
    /// Bytes positively acknowledged before failure, never an attempted count.
    pub written: usize,
    pub error: FileError,
}

fn read_once(reader: &mut impl Read, dst: &mut [u8]) -> Result<ReadOutcome, FileError> {
    if dst.len() > MAX_TRANSFER_BYTES {
        return Err(FileError::TransferTooLarge);
    }
    if dst.is_empty() {
        return Ok(ReadOutcome::EmptyRequest);
    }
    // Read through initialized staging storage so the caller's initialized
    // suffix is unchanged, even if a provider modifies storage before Err.
    let mut scratch = Vec::new();
    scratch
        .try_reserve_exact(dst.len())
        .map_err(|_| FileError::AllocationFailed)?;
    scratch.resize(dst.len(), 0);
    let count = reader.read(&mut scratch)?;
    if count > dst.len() {
        return Err(FileError::InvalidHostCount);
    }
    if let Some(count) = NonZeroUsize::new(count) {
        dst[..count.get()].copy_from_slice(&scratch[..count.get()]);
        Ok(ReadOutcome::Bytes(count))
    } else {
        Ok(ReadOutcome::Eof)
    }
}

fn write_once(writer: &mut impl Write, src: &[u8]) -> Result<WriteOutcome, FileError> {
    if src.len() > MAX_TRANSFER_BYTES {
        return Err(FileError::TransferTooLarge);
    }
    if src.is_empty() {
        return Ok(WriteOutcome::EmptyRequest);
    }
    let count = writer.write(src)?;
    if count > src.len() {
        return Err(FileError::InvalidHostCount);
    }
    NonZeroUsize::new(count)
        .map(WriteOutcome::Bytes)
        .ok_or(FileError::WriteZero)
}

fn write_all_bounded(
    writer: &mut impl Write,
    src: &[u8],
    attempts: usize,
) -> Result<usize, WriteFailure> {
    let fail = |written, error| WriteFailure { written, error };
    if src.len() > MAX_TRANSFER_BYTES {
        return Err(fail(0, FileError::TransferTooLarge));
    }
    if attempts > MAX_WRITE_ATTEMPTS {
        return Err(fail(0, FileError::InvalidAttemptBudget));
    }
    let mut written = 0;
    for _ in 0..attempts {
        if written == src.len() {
            break;
        }
        match write_once(writer, &src[written..]) {
            Ok(WriteOutcome::Bytes(count)) => written += count.get(),
            Ok(WriteOutcome::EmptyRequest) => break,
            Err(error) => return Err(fail(written, error)),
        }
    }
    if written == src.len() {
        Ok(written)
    } else {
        Err(fail(written, FileError::AttemptBudgetExhausted))
    }
}

/// A unique read-only file owner; no descriptor, address, or cloning API.
///
/// ```compile_fail,E0382
/// use rable_runtime::file::ReadFile;
/// fn duplicate(file: ReadFile) {
///     file.close();
///     file.close(); // consumed
/// }
/// ```
pub struct ReadFile {
    file: File,
}

impl ReadFile {
    /// Opens an existing regular file without changing its contents.
    /// Final symlinks and special files are rejected in a stable namespace.
    /// This is not a guarantee against concurrent namespace mutation.
    pub fn open(path: &[u8]) -> Result<Self, FileError> {
        let path = checked_path(path)?;
        if !fs::symlink_metadata(path)?.is_file() {
            return Err(FileError::NotRegularFile);
        }
        let file = File::open(path)?;
        if !file.metadata()?.is_file() {
            return Err(FileError::NotRegularFile);
        }
        Ok(Self { file })
    }

    /// Reads once, with any interruption or other OS error reported directly.
    /// Only the positively reported prefix changes; input must be initialized.
    pub fn read(&mut self, dst: &mut [u8]) -> Result<ReadOutcome, FileError> {
        read_once(&mut self.file, dst)
    }

    /// Consumes the owner. Rust File drop does not expose a close error.
    /// This does not report that the OS closed successfully or persisted data.
    pub fn close(self) {
        drop(self);
    }
}

/// A unique write-only capability for a newly created regular file.
///
/// ```compile_fail,E0382
/// use rable_runtime::file::WriteFile;
/// fn duplicate(mut file: WriteFile) {
///     let mut owner = file;
///     owner.write(b"one").unwrap();
///     file.write(b"two").unwrap(); // moved
/// }
/// ```
pub struct WriteFile {
    file: File,
}

impl WriteFile {
    /// Atomically requires a nonexistent destination. Never truncates a
    /// pre-existing file, follows a final symlink or opens a device for output.
    /// Caller is responsible for selecting a trusted parent directory.
    pub fn create_new(path: &[u8]) -> Result<Self, FileError> {
        let path = checked_path(path)?;
        let file = OpenOptions::new().write(true).create_new(true).open(path)?;
        if !file.metadata()?.is_file() {
            return Err(FileError::NotRegularFile);
        }
        Ok(Self { file })
    }

    /// Writes once. A short transfer is returned rather than silently retried.
    /// The borrowed bytes are not retained, and no caller pointer escapes.
    pub fn write(&mut self, src: &[u8]) -> Result<WriteOutcome, FileError> {
        write_once(&mut self.file, src)
    }

    /// Reports acknowledged prefix on failure, including budget exhaustion.
    /// Interrupted calls return immediately rather than retrying indefinitely.
    pub fn write_all(&mut self, src: &[u8], attempts: usize) -> Result<usize, WriteFailure> {
        write_all_bounded(&mut self.file, src, attempts)
    }

    /// Explicit durability request, separate from acceptance of write bytes.
    /// Host filesystem/device guarantees apply; directory durability is not
    /// implied by this call.
    pub fn sync(&self) -> Result<(), FileError> {
        self.file.sync_all().map_err(FileError::from)
    }

    /// Consumes the owner without implying durability or reporting close errors.
    pub fn close(self) {
        drop(self);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        collections::VecDeque,
        path::PathBuf,
        sync::atomic::{AtomicU64, Ordering},
    };

    // Each directory belongs exclusively to a test. No path is reused from a
    // previous test invocation; a collision is never cleaned up as our own.
    struct Scratch(PathBuf);

    impl Scratch {
        fn new() -> Self {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            for _ in 0..1024 {
                let seq = NEXT.fetch_add(1, Ordering::Relaxed);
                let path = std::env::temp_dir()
                    .join(format!("rable-file-test-{}-{seq}", std::process::id()));
                match fs::create_dir(&path) {
                    Ok(()) => return Self(path),
                    Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
                    Err(e) => panic!("test scratch creation: {e}"),
                }
            }
            panic!("test scratch names exhausted");
        }

        fn path(&self, name: &str) -> PathBuf {
            self.0.join(name)
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            // Remove only the directory this instance successfully created.
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn bytes(path: &Path) -> &[u8] {
        path.to_str().expect("UTF-8 test path").as_bytes()
    }

    #[test]
    fn path_validation_runs_before_open() {
        for (path, error) in [
            (&b""[..], FileError::EmptyPath),
            (&b"a\0b"[..], FileError::EmbeddedNul),
            (&b"\xff"[..], FileError::InvalidPathUtf8),
            (&[b'x'; MAX_PATH_BYTES + 1][..], FileError::PathTooLong),
        ] {
            assert_eq!(ReadFile::open(path).err(), Some(error));
            assert_eq!(WriteFile::create_new(path).err(), Some(error));
        }
    }

    #[test]
    fn real_file_read_write_eof_and_untouched_suffix() {
        let scratch = Scratch::new();
        let path = scratch.path("䠩�.txt");
        let p = bytes(&path);
        let mut writer = WriteFile::create_new(p).unwrap();
        assert_eq!(writer.write(b"").unwrap(), WriteOutcome::EmptyRequest);
        assert_eq!(writer.write_all(b"first", 4), Ok(5));
        assert_eq!(writer.write_all(b"\x00last", 4), Ok(5));
        writer.sync().unwrap();
        writer.close();

        let mut reader = ReadFile::open(p).unwrap();
        let mut dst = [99_u8; 8];
        assert_eq!(reader.read(&mut []).unwrap(), ReadOutcome::EmptyRequest);
        assert_eq!(
            reader.read(&mut dst).unwrap(),
            ReadOutcome::Bytes(NonZeroUsize::new(8).unwrap())
        );
        assert_eq!(&dst, b"first\x00la");
        dst.fill(99);
        assert_eq!(
            reader.read(&mut dst).unwrap(),
            ReadOutcome::Bytes(NonZeroUsize::new(2).unwrap())
        );
        assert_eq!(&dst, b"stcccccc");
        assert_eq!(reader.read(&mut dst).unwrap(), ReadOutcome::Eof);
        assert_eq!(&dst, b"stcccccc");
        reader.close();
        assert_eq!(fs::read(path).unwrap(), b"first\x00last");
    }

    #[test]
    fn empty_file_reports_eof_after_nonempty_request() {
        let scratch = Scratch::new();
        let path = scratch.path("empty");
        WriteFile::create_new(bytes(&path)).unwrap().close();
        let mut reader = ReadFile::open(bytes(&path)).unwrap();
        let mut dst = [41_u8; 1];
        assert_eq!(reader.read(&mut []).unwrap(), ReadOutcome::EmptyRequest);
        assert_eq!(reader.read(&mut dst).unwrap(), ReadOutcome::Eof);
        assert_eq!(dst, [41]);
        reader.close();
    }

    #[test]
    fn reject_existing_output_and_missing_input() {
        let scratch = Scratch::new();
        let path = scratch.path("missing");
        assert!(matches!(
            ReadFile::open(bytes(&path)).err(),
            Some(FileError::Os {
                kind: io::ErrorKind::NotFound,
                ..
            })
        ));
        let path = scratch.path("existing");
        fs::write(&path, "original").unwrap();
        assert!(matches!(
            WriteFile::create_new(bytes(&path)).err(),
            Some(FileError::Os {
                kind: io::ErrorKind::AlreadyExists,
                ..
            })
        ));
        assert_eq!(fs::read(path).unwrap(), b"original");
        assert_eq!(
            ReadFile::open(bytes(&scratch.0)).err(),
            Some(FileError::NotRegularFile)
        );
    }

    #[cfg(unix)]
    #[test]
    fn stable_final_symlink_is_rejected_without_touching_target() {
        let scratch = Scratch::new();
        let target = scratch.path("target");
        let link = scratch.path("link");
        fs::write(&target, b"unchanged").unwrap();
        std::os::unix::fs::symlink(&target, &link).unwrap();
        assert_eq!(
            ReadFile::open(bytes(&link)).err(),
            Some(FileError::NotRegularFile)
        );
        assert!(WriteFile::create_new(bytes(&link)).is_err());
        assert_eq!(fs::read(target).unwrap(), b"unchanged");
    }

    #[test]
    fn real_file_transfer_limit_and_exact_boundary() {
        let scratch = Scratch::new();
        let path = scratch.path("limit");
        let mut writer = WriteFile::create_new(bytes(&path)).unwrap();
        let input = vec![23_u8; MAX_TRANSFER_BYTES + 1];
        assert_eq!(writer.write(&input), Err(FileError::TransferTooLarge));
        assert_eq!(
            writer.write_all(&input, 2),
            Err(WriteFailure {
                written: 0,
                error: FileError::TransferTooLarge
            })
        );
        assert_eq!(
            writer.write_all(&input[..MAX_TRANSFER_BYTES], 4),
            Ok(MAX_TRANSFER_BYTES)
        );
        writer.close();
        let mut reader = ReadFile::open(bytes(&path)).unwrap();
        let mut dst = vec![17_u8; MAX_TRANSFER_BYTES + 1];
        assert_eq!(reader.read(&mut dst), Err(FileError::TransferTooLarge));
        assert!(dst.iter().all(|&b| b == 17));
        let n = reader.read(&mut dst[..MAX_TRANSFER_BYTES]).unwrap();
        assert_eq!(
            n,
            ReadOutcome::Bytes(NonZeroUsize::new(MAX_TRANSFER_BYTES).unwrap())
        );
        assert!(dst[..MAX_TRANSFER_BYTES].iter().all(|&b| b == 23));
        assert_eq!(dst[MAX_TRANSFER_BYTES], 17);
    }

    struct FaultyRead {
        outcome: Result<usize, io::ErrorKind>,
        called: bool,
    }

    impl Read for FaultyRead {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            self.called = true;
            buf.fill(77);
            self.outcome.map_err(io::Error::from)
        }
    }

    #[test]
    fn read_reports_interruption_error_and_invalid_host_count_without_mutation() {
        let mut dst = [33; 4];
        let mut fake = FaultyRead {
            outcome: Err(io::ErrorKind::Interrupted),
            called: false,
        };
        assert_eq!(read_once(&mut fake, &mut []), Ok(ReadOutcome::EmptyRequest));
        assert!(!fake.called);
        assert_eq!(
            read_once(&mut fake, &mut dst),
            Err(FileError::Os {
                kind: io::ErrorKind::Interrupted,
                code: None
            })
        );
        assert!(fake.called);
        assert_eq!(dst, [33; 4]);
        fake.outcome = Ok(5);
        assert_eq!(
            read_once(&mut fake, &mut dst),
            Err(FileError::InvalidHostCount)
        );
        assert_eq!(dst, [33; 4]);
        fake.outcome = Ok(2);
        assert_eq!(
            read_once(&mut fake, &mut dst),
            Ok(ReadOutcome::Bytes(NonZeroUsize::new(2).unwrap()))
        );
        assert_eq!(dst, [77, 77, 33, 33]);
        fake.outcome = Ok(0);
        assert_eq!(read_once(&mut fake, &mut dst), Ok(ReadOutcome::Eof));
        assert_eq!(dst, [77, 77, 33, 33]);
    }

    #[derive(Default)]
    struct ScriptedWriter {
        outcomes: VecDeque<Result<usize, io::ErrorKind>>,
        accepted: Vec<u8>,
        calls: usize,
    }

    impl Write for ScriptedWriter {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            self.calls += 1;
            let n = self
                .outcomes
                .pop_front()
                .expect("unexpected write attempt")
                .map_err(io::Error::from)?;
            if n <= buf.len() {
                self.accepted.extend_from_slice(&buf[..n]);
            }
            Ok(n)
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn bounded_write_all_reports_partial_progress_on_budget_and_errors() {
        for (steps, budget, outcome, accepted) in [
            (
                vec![Ok(2), Ok(1)],
                2,
                Err(WriteFailure {
                    written: 3,
                    error: FileError::AttemptBudgetExhausted,
                }),
                &b"abc"[..],
            ),
            (
                vec![Ok(2), Ok(0)],
                8,
                Err(WriteFailure {
                    written: 2,
                    error: FileError::WriteZero,
                }),
                &b"ab"[..],
            ),
            (
                vec![Ok(2), Err(io::ErrorKind::Interrupted)],
                8,
                Err(WriteFailure {
                    written: 2,
                    error: FileError::Os {
                        kind: io::ErrorKind::Interrupted,
                        code: None,
                    },
                }),
                &b"ab"[..],
            ),
            (vec![Ok(1), Ok(3)], 8, Ok(4), &b"abcd"[..]),
            (
                vec![Ok(5)],
                7,
                Err(WriteFailure {
                    written: 0,
                    error: FileError::InvalidHostCount,
                }),
                &b""[..],
            ),
            (
                vec![],
                0,
                Err(WriteFailure {
                    written: 0,
                    error: FileError::AttemptBudgetExhausted,
                }),
                &b""[..],
            ),
            (
                vec![],
                MAX_WRITE_ATTEMPTS + 1,
                Err(WriteFailure {
                    written: 0,
                    error: FileError::InvalidAttemptBudget,
                }),
                &b""[..],
            ),
        ] {
            let count = steps.len();
            let mut writer = ScriptedWriter {
                outcomes: steps.into(),
                ..Default::default()
            };
            assert_eq!(write_all_bounded(&mut writer, b"abcd", budget), outcome);
            assert_eq!(writer.accepted, accepted);
            assert_eq!(writer.calls, count);
        }
    }

    #[test]
    fn short_write_once_and_zero_request_do_not_retry() {
        let mut writer = ScriptedWriter {
            outcomes: [Ok(2)].into(),
            ..Default::default()
        };
        assert_eq!(write_once(&mut writer, b""), Ok(WriteOutcome::EmptyRequest));
        assert_eq!(write_all_bounded(&mut writer, b"", 0), Ok(0));
        assert_eq!(writer.calls, 0);
        assert_eq!(
            write_once(&mut writer, b"abcd"),
            Ok(WriteOutcome::Bytes(NonZeroUsize::new(2).unwrap()))
        );
        assert_eq!(writer.accepted, b"ab");
        assert_eq!(writer.calls, 1);
    }
}
