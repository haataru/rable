//! Original ranked scalar-loop private linkage. The fixed test observer is
//! unchanged; the explicitly feature-gated canonical model route independently
//! checks owner snapshots for a single finite schedule. No generated process,
//! arbitrary CFG, linked image publication, or full write-trace claim.
#[cfg(test)]
use super::implicit_stream_loop::{Row, reference_rows};
use super::implicit_stream_loop_reloc::Candidate;
use rable_semantics::{
    ElfStreamObservation, Stdin, StreamPolicy,
    stream_loop_reference::{Completion, Incomplete, ReadOutcome, Report},
};
#[cfg(test)]
use rable_semantics::{byte_vec::ReserveOutcome, model_linux_stream_elf};
use std::{
    fs::{self, File, OpenOptions},
    os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt},
    path::PathBuf,
};
type R<T> = Result<T, String>;
const IMAGE_LIMIT: u64 = 16 * 1024 * 1024;
const FUEL: u64 = 5_000_000;
fn err(s: &str) -> String {
    format!("implicit scalar stream O0 fixed link: {s}")
}
fn io(e: std::io::Error) -> String {
    e.to_string()
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Identity {
    dev: u64,
    ino: u64,
    uid: u32,
    mode: u32,
    links: u64,
    len: u64,
}
impl Identity {
    fn of(m: &fs::Metadata) -> Self {
        Self {
            dev: m.dev(),
            ino: m.ino(),
            uid: m.uid(),
            mode: m.mode(),
            links: m.nlink(),
            len: m.len(),
        }
    }
}
/// Exact compiler-linked original retained in a private directory, read-only
/// and lacking any process, permission transition or path getter API.
struct Retained {
    dir: tempfile::TempDir,
    held_dir: File,
    dir_id: Identity,
    file: File,
    path: PathBuf,
    id: Identity,
    bytes: Vec<u8>,
}
#[cfg(feature = "own-o0-scalar-stream-model")]
struct ClosedReadback {
    bytes: Box<[u8]>,
    readback: Box<[u8]>,
}

impl Retained {
    fn link(c: &Candidate<'_>, buffer: &[u8], io_runtime: &[u8]) -> R<Self> {
        c.validate_fixed_runtime(buffer, io_runtime)?;
        let dir = tempfile::Builder::new()
            .prefix("rable-own-scalar-stream-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .map_err(io)?;
        let held_dir = OpenOptions::new()
            .read(true)
            .custom_flags(0o200000 | 0o400000)
            .open(dir.path())
            .map_err(io)?;
        let initial = Identity::of(&held_dir.metadata().map_err(io)?);
        if initial.mode & 0o7777 != 0o700
            || initial != Identity::of(&fs::symlink_metadata(dir.path()).map_err(io)?)
        {
            return Err(err("private directory identity differs"));
        }
        let path = dir.path().join("original");
        if !matches!(fs::symlink_metadata(&path),Err(e) if e.kind()==std::io::ErrorKind::NotFound) {
            return Err(err("linked output already present"));
        }
        crate::link_parts(c.object(), Some(buffer), Some(io_runtime), &path)?;
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(0o400000)
            .open(&path)
            .map_err(io)?;
        let metadata = file.metadata().map_err(io)?;
        if !metadata.is_file()
            || metadata.nlink() != 1
            || metadata.uid() != initial.uid
            || !(1..=IMAGE_LIMIT).contains(&metadata.len())
        {
            return Err(err("fixed original inode differs"));
        }
        file.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(io)?;
        let id = Identity::of(&file.metadata().map_err(io)?);
        let dir_id = Identity::of(&held_dir.metadata().map_err(io)?);
        if (dir_id.dev, dir_id.ino, dir_id.uid, dir_id.mode)
            != (initial.dev, initial.ino, initial.uid, initial.mode)
        {
            return Err(err("directory changed during link"));
        }
        let mut bytes = vec![0; id.len as usize];
        file.read_exact_at(&mut bytes, 0).map_err(io)?;
        let this = Self {
            dir,
            held_dir,
            dir_id,
            file,
            path,
            id,
            bytes,
        };
        this.check()?;
        c.bind_linked_image(&this.bytes)?;
        Ok(this)
    }
    fn check(&self) -> R<()> {
        let dir = self.held_dir.metadata().map_err(io)?;
        let named_dir = fs::symlink_metadata(self.dir.path()).map_err(io)?;
        let named = fs::symlink_metadata(&self.path).map_err(io)?;
        let held = self.file.metadata().map_err(io)?;
        if !dir.is_dir()
            || !named_dir.is_dir()
            || Identity::of(&dir) != self.dir_id
            || Identity::of(&named_dir) != self.dir_id
            || self.dir_id.mode & 0o7777 != 0o700
            || !held.is_file()
            || !named.is_file()
            || Identity::of(&held) != self.id
            || Identity::of(&named) != self.id
            || self.id.mode & 0o7777 != 0o400
            || self.id.links != 1
            || self.id.uid != self.dir_id.uid
            || self.id.len != self.bytes.len() as u64
        {
            return Err(err(
                "retained directory or original inode/mode/extent differs",
            ));
        }
        let mut actual = vec![0; self.bytes.len()];
        self.file.read_exact_at(&mut actual, 0).map_err(io)?;
        if actual != self.bytes {
            return Err(err("retained original bytes changed"));
        }
        let inventory = fs::read_dir(self.dir.path())
            .map_err(io)?
            .map(|e| e.map(|e| e.file_name()))
            .collect::<Result<std::collections::BTreeSet<_>, _>>()
            .map_err(io)?;
        if inventory != [std::ffi::OsString::from("original")].into() {
            return Err(err("retained private directory inventory differs"));
        }
        Ok(())
    }
    /// Read the same held original one last time, verify its whole inode
    /// identity, and remove private link storage before data can leave.
    #[cfg(feature = "own-o0-scalar-stream-model")]
    fn readback_and_close(self) -> R<ClosedReadback> {
        self.check()?;
        let mut readback = vec![0; self.bytes.len()];
        self.file.read_exact_at(&mut readback, 0).map_err(io)?;
        self.check()?;
        if readback != self.bytes {
            return Err(err("final whole scalar stream image readback differs"));
        }
        let Self {
            dir,
            held_dir,
            file,
            bytes,
            ..
        } = self;
        drop(file);
        drop(held_dir);
        dir.close().map_err(io)?;
        Ok(ClosedReadback {
            bytes: bytes.into_boxed_slice(),
            readback: readback.into_boxed_slice(),
        })
    }
}

fn stdin(value: ReadOutcome) -> Stdin {
    match value {
        ReadOutcome::Byte(b) => Stdin::Byte(b),
        ReadOutcome::Eof => Stdin::Eof,
        ReadOutcome::Error => Stdin::Error,
    }
}
/// The unchanged observer decorates a syscall failure with exact decoded
/// instruction PC. Bind the only allowed missing reason to the original
/// retained fixed read helper, rather than accepting an arbitrary suffix.
fn missing_error(image: &[u8]) -> R<String> {
    use object_reader::{Object, ObjectSection, ObjectSymbol, read::elf::ElfFile64};
    let file = ElfFile64::<object_reader::Endianness>::parse(image)
        .map_err(|why| err(&why.to_string()))?;
    let mut syms = file
        .symbols()
        .filter(|s| s.name() == Ok("rable_io_read_byte"));
    let s = syms.next().ok_or_else(|| err("fixed read symbol absent"))?;
    if syms.next().is_some() || !s.is_definition() || !s.is_global() {
        return Err(err("fixed read symbol identity differs"));
    }
    let sec = file
        .section_by_index(
            s.section_index()
                .ok_or_else(|| err("fixed read section absent"))?,
        )
        .map_err(|why| err(&why.to_string()))?;
    let raw = sec
        .data_range(s.address(), s.size())
        .map_err(|why| err(&why.to_string()))?
        .ok_or_else(|| err("fixed read bytes absent"))?;
    let sites: Vec<_> = raw
        .windows(2)
        .enumerate()
        .filter_map(|(i, b)| (b == [0x0f, 0x05]).then_some(i))
        .collect();
    let [offset] = sites.as_slice() else {
        return Err(err("fixed read syscall inventory differs"));
    };
    let pc = s
        .address()
        .checked_add(*offset as u64)
        .ok_or_else(|| err("fixed read syscall extent"))?;
    Ok(format!(
        "stream read schedule exhausted (inconclusive) at {pc:#x} (Syscall)"
    ))
}
fn compare_report(
    report: &Report,
    actual: &Result<ElfStreamObservation, String>,
    missing: &str,
) -> R<()> {
    match (&report.completion, actual) {
        (Completion::Returned(_), Ok(observed)) => {
            let expected = report
                .returned_length()
                .ok_or_else(|| err("source result absent"))?;
            if observed.elf.exit_arg != expected
                || observed.elf.exit != expected as u8
                || observed.reads
                    != report
                        .reads
                        .iter()
                        .map(|r| stdin(r.response))
                        .collect::<Vec<_>>()
            {
                return Err(err(
                    "full result or completed read chronology differs from original source",
                ));
            }
        }
        (Completion::Incomplete(Incomplete::MissingReadResponse), Err(why)) if why == missing => {
            // Old stream observer exposes no partial observation in this mode.
            // We establish typed missing-schedule rejection only, not a
            // partially observed owner snapshot/trace or a normal EOF.
        }
        _ => {
            return Err(err(
                "original normal/missing outcome differs from actual decoder",
            ));
        }
    }
    Ok(())
}
#[cfg(test)]
fn compare(row: &Row, actual: &Result<ElfStreamObservation, String>, missing: &str) -> R<()> {
    compare_report(&row.report, actual, missing)
}
#[test]
fn actual_own_o0_original_scalar_stream_ranked_fixed_rows_no_launch() {
    const SOURCE: &str =
        include_str!("../../../rable-mir/tests/fixtures/byte-buffer/bounded-stream-loop.rb");
    let buffer = crate::buffer_link::compile_buffer_runtime(false, false).unwrap();
    let io = crate::io_link::compile_runtime().unwrap();
    let mut total = (0, 0);
    for n in [0, 1, 7, 64] {
        let ast = rable_syntax::parse(&SOURCE.replace(" 64", &format!(" {n}"))).unwrap();
        let original = rable_mir::stream_loop::lower_source(&ast).unwrap();
        let proof = rable_logic::verify_bounded_stream(&original).unwrap();
        let c = Candidate::build(&proof).unwrap();
        assert_eq!(c.emission().rank.limit, n);
        let retained = Retained::link(&c, &buffer, &io).unwrap();
        let missing = missing_error(&retained.bytes).unwrap();
        let mut counts = (0, 0);
        for row in reference_rows(&proof).unwrap() {
            retained.check().unwrap();
            let reads: Vec<_> = row.reads.iter().copied().map(stdin).collect();
            let actual = model_linux_stream_elf(
                &retained.bytes,
                FUEL,
                StreamPolicy {
                    reads: &reads,
                    max_reads: n,
                    allow_mmap_at_most: if row.reserve == ReserveOutcome::Available {
                        n
                    } else {
                        0
                    },
                },
            );
            compare(&row, &actual, &missing).unwrap_or_else(|why| {
                panic!(
                    "{why}; bound={n}, reserve={:?}, expected={:?}, actual={actual:?}",
                    row.reserve, row.report.completion
                )
            });
            match actual {
                Ok(observed) => {
                    counts.0 += 1;
                    let mut wrong = observed.clone();
                    wrong.elf.exit_arg ^= 1 << 32;
                    assert!(compare(&row, &Ok(wrong), &missing).is_err());
                    let mut wrong = observed;
                    wrong.reads.push(Stdin::Eof);
                    assert!(compare(&row, &Ok(wrong), &missing).is_err());
                }
                Err(_) => {
                    counts.1 += 1;
                    assert!(
                        compare(
                            &row,
                            &Err(
                                "stream read schedule exhausted (inconclusive) at 0x0 (Syscall)"
                                    .into()
                            ),
                            &missing
                        )
                        .is_err()
                    );
                    assert!(
                        compare(
                            &row,
                            &Err("stream read bound exhausted (inconclusive)".into()),
                            &missing
                        )
                        .is_err()
                    );
                }
            }
            retained.check().unwrap();
        }
        c.bind_linked_image(&retained.bytes).unwrap();
        assert_eq!(counts, (2 + 2 * n as usize, n as usize));
        total.0 += counts.0;
        total.1 += counts.1;
        eprintln!(
            "own O0 scalar StreamLoop limit {n}: {} retained linked bytes, {} completed rows + {} precise missing-response rejections",
            retained.bytes.len(),
            counts.0,
            counts.1
        );
    }
    assert_eq!(total, (152, 72));
}

#[cfg(test)]
#[path = "implicit_stream_loop_fixed_smoke.rs"]
mod fixed_smoke;

#[path = "implicit_stream_owner_cutpoints.rs"]
mod owner_cutpoints;

#[cfg(feature = "own-o0-scalar-stream-model")]
pub use owner_cutpoints::{
    OwnO0ScalarStreamCoveragePhase, OwnO0ScalarStreamCoverageReport, OwnO0ScalarStreamCoverageRow,
    OwnO0ScalarStreamLinkedArtifact, OwnO0ScalarStreamModelReport, OwnO0ScalarStreamPolicy,
    OwnO0ScalarStreamReserve, compile_experimental_own_scalar_stream_linked,
    validate_experimental_own_scalar_stream,
};
