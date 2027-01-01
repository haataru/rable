//! Retained original bounded bulk stream image and independent finite
//! observations over the actual linked bytes. No generated process.
#[cfg(any(test, feature = "own-o0-bulk-stream-native-preflight"))]
use super::implicit_bulk_stream_loop::{Reply, Row, reference_rows};
use super::implicit_bulk_stream_reloc::Candidate;
use rable_semantics::{
    BulkResponseKind, BulkStdin, BulkStreamPolicy, ElfBulkStreamObservation,
    bulk_stream_reference::{Completion, Fault, Incomplete, Report, ResponseKind},
};
#[cfg(test)]
use rable_semantics::{byte_vec::ReserveOutcome, model_linux_bulk_stream_elf};
use std::{
    fs::{self, File, OpenOptions},
    os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt},
    path::PathBuf,
};
type R<T> = Result<T, String>;
const IMAGE_LIMIT: u64 = 16 * 1024 * 1024;
const FUEL: u64 = 5_000_000;
fn err(s: &str) -> String {
    format!("implicit bulk stream O0 fixed link: {s}")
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
impl Retained {
    fn link(c: &Candidate<'_>, runtime: &[u8]) -> R<Self> {
        c.validate_fixed_runtime(runtime)?;
        let dir = tempfile::Builder::new()
            .prefix("rable-own-bulk-stream-")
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
        crate::link_parts(c.object(), Some(runtime), None, &path)?;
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
    #[cfg(feature = "own-o0-bulk-stream-linked")]
    fn readback_and_close(self) -> R<Box<[u8]>> {
        self.check()?;
        let mut bytes = vec![0; self.bytes.len()];
        self.file.read_exact_at(&mut bytes, 0).map_err(io)?;
        self.check()?;
        if bytes != self.bytes {
            return Err(err("final bulk stream readback differs"));
        }
        let Self {
            dir,
            held_dir,
            file,
            ..
        } = self;
        drop(file);
        drop(held_dir);
        dir.close().map_err(io)?;
        Ok(bytes.into_boxed_slice())
    }
}

#[cfg(test)]
fn actual_reply(row: &Reply) -> BulkStdin<'_> {
    match row {
        Reply::Data(bytes) => BulkStdin::Data(bytes),
        Reply::Eof => BulkStdin::Eof,
        Reply::Error => BulkStdin::Error,
    }
}
fn read_errors(image: &[u8]) -> R<(String, String)> {
    use object_reader::{Object, ObjectSection, ObjectSymbol, read::elf::ElfFile64};
    let file = ElfFile64::<object_reader::Endianness>::parse(image)
        .map_err(|why| err(&why.to_string()))?;
    let mut syms = file
        .symbols()
        .filter(|s| s.name() == Ok(crate::buffer_link::STREAM_READ_FUNCTION.0));
    let s = syms
        .next()
        .ok_or_else(|| err("fixed bulk-read symbol absent"))?;
    if syms.next().is_some() || !s.is_definition() || !s.is_global() {
        return Err(err("fixed bulk-read symbol identity differs"));
    }
    let sec = file
        .section_by_index(
            s.section_index()
                .ok_or_else(|| err("fixed bulk-read section absent"))?,
        )
        .map_err(|why| err(&why.to_string()))?;
    let raw = sec
        .data_range(s.address(), s.size())
        .map_err(|why| err(&why.to_string()))?
        .ok_or_else(|| err("fixed bulk-read bytes absent"))?;
    let sites: Vec<_> = raw
        .windows(2)
        .enumerate()
        .filter_map(|(i, b)| (b == [0x0f, 0x05]).then_some(i))
        .collect();
    let [offset] = sites.as_slice() else {
        return Err(err("fixed bulk-read syscall inventory differs"));
    };
    let pc = s
        .address()
        .checked_add(*offset as u64)
        .ok_or_else(|| err("fixed bulk-read syscall extent"))?;
    Ok((
        format!("bulk stream read schedule exhausted (inconclusive) at {pc:#x} (Syscall)"),
        format!("malformed bulk data response (inconclusive) at {pc:#x} (Syscall)"),
    ))
}
#[cfg(test)]
fn compare(
    row: &Row,
    actual: &Result<ElfBulkStreamObservation, String>,
    errors: &(String, String),
) -> R<()> {
    compare_report(&row.report, actual, errors)
}
fn compare_report(
    report: &Report,
    actual: &Result<ElfBulkStreamObservation, String>,
    errors: &(String, String),
) -> R<()> {
    match (&report.completion, actual) {
        (Completion::Returned(_), Ok(observed)) => {
            let expected = report
                .returned_length()
                .ok_or_else(|| err("original full length absent"))?;
            if observed.elf.exit_arg != expected
                || observed.elf.exit != expected as u8
                || observed.total != report.total
                || observed.reads.len() != report.reads.len()
            {
                return Err(err("bulk full result/total/read count differs"));
            }
            let mut prefix = vec![];
            for (s, m) in report.reads.iter().zip(&observed.reads) {
                let kind = match s.response {
                    ResponseKind::Data => BulkResponseKind::Data,
                    ResponseKind::Eof => BulkResponseKind::Eof,
                    ResponseKind::Error => BulkResponseKind::Error,
                };
                if (kind, s.requested, s.actual, s.status, s.bytes.as_slice())
                    != (
                        m.response,
                        m.requested,
                        m.actual,
                        m.status,
                        m.bytes.as_slice(),
                    )
                {
                    return Err(err(
                        "bulk completed requested/count/status/transferred bytes differ",
                    ));
                }
                prefix.extend_from_slice(&m.bytes);
            }
            if report.prefix.as_ref().is_none_or(|p| p.bytes != prefix) {
                return Err(err("bulk completed transferred prefix differs"));
            }
            // Old unchanged model validates the original exact mapped extent
            // and transfer before recording a completed request. It does not
            // expose a separate retained initialized-owner snapshot.
        }
        (Completion::Incomplete(Incomplete::MissingReadResponse), Err(why)) if why == &errors.0 => {
        }
        (Completion::Fault(Fault::MalformedData { .. }), Err(why)) if why == &errors.1 => {}
        _ => {
            return Err(err(
                "bulk source completed/missing/malformed kind differs from actual decoder",
            ));
        }
    }
    Ok(())
}
#[test]
fn actual_own_o0_original_bulk_stream_fixed_rows_no_launch() {
    const SOURCE: &str =
        include_str!("../../../rable-mir/tests/fixtures/byte-buffer/bulk-stream-loop.rb");
    let runtime = crate::buffer_link::compile_stream_runtime().unwrap();
    let mut total = (0, 0, 0);
    for n in [0, 1, 17, 4096] {
        let ast = rable_syntax::parse(&SOURCE.replace("4096", &n.to_string())).unwrap();
        let original = rable_mir::bulk_stream_loop::lower_source(&ast).unwrap();
        let proof = rable_logic::verify_bounded_bulk_stream(&original).unwrap();
        let c = Candidate::build(&proof).unwrap();
        assert_eq!(c.emission().rank.limit, n);
        let retained = Retained::link(&c, &runtime).unwrap();
        let errors = read_errors(&retained.bytes).unwrap();
        let mut counts = (0, 0, 0);
        for row in reference_rows(&proof).unwrap() {
            retained.check().unwrap();
            let reads: Vec<_> = row.replies.iter().map(actual_reply).collect();
            let actual = model_linux_bulk_stream_elf(
                &retained.bytes,
                FUEL,
                BulkStreamPolicy {
                    reads: &reads,
                    max_bytes: n,
                    allow_mmap_at_most: if row.reserve == ReserveOutcome::Available {
                        n
                    } else {
                        0
                    },
                },
            );
            compare(&row, &actual, &errors).unwrap_or_else(|why| {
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
                    assert!(compare(&row, &Ok(wrong), &errors).is_err());
                    let mut wrong = observed.clone();
                    wrong.total ^= 1;
                    assert!(compare(&row, &Ok(wrong), &errors).is_err());
                    if let Some(first) = observed.reads.first() {
                        let mut wrong = observed.clone();
                        wrong.reads[0].requested ^= 1;
                        assert!(compare(&row, &Ok(wrong), &errors).is_err());
                        if !first.bytes.is_empty() {
                            let mut wrong = observed;
                            wrong.reads[0].bytes[0] ^= 1;
                            assert!(compare(&row, &Ok(wrong), &errors).is_err());
                        }
                    }
                }
                Err(_)
                    if matches!(
                        row.report.completion,
                        Completion::Incomplete(Incomplete::MissingReadResponse)
                    ) =>
                {
                    counts.1 += 1;
                    assert!(compare(&row, &Err(errors.1.clone()), &errors).is_err());
                }
                Err(_) => {
                    counts.2 += 1;
                    assert!(compare(&row, &Err(errors.0.clone()), &errors).is_err());
                }
            }
            retained.check().unwrap();
        }
        c.bind_linked_image(&retained.bytes).unwrap();
        assert_eq!(
            counts,
            match n {
                0 => (2, 0, 0),
                1 => (4, 1, 2),
                17 => (7, 2, 2),
                4096 => (15, 6, 2),
                _ => unreachable!(),
            }
        );
        total.0 += counts.0;
        total.1 += counts.1;
        total.2 += counts.2;
        eprintln!(
            "own O0 bulk StreamLoop limit {n}: {} retained bytes, {} completed + {} missing + {} malformed",
            retained.bytes.len(),
            counts.0,
            counts.1,
            counts.2
        );
    }
    assert_eq!(total, (28, 9, 6));
}

#[cfg(test)]
#[path = "implicit_bulk_stream_fixed_smoke.rs"]
mod fixed_smoke;

#[path = "implicit_bulk_owner_cutpoints.rs"]
mod owner_cutpoints;
#[cfg(feature = "own-o0-bulk-stream-nonexec")]
pub use owner_cutpoints::OwnBulkStreamOutputDirectory;
#[cfg(feature = "own-o0-bulk-stream-linked")]
pub use owner_cutpoints::{OwnBulkStreamLinkedModel, model_experimental_own_bulk_stream_linked};
#[cfg(feature = "own-o0-bulk-stream-native-preflight")]
#[path = "implicit_bulk_native_preflight.rs"]
mod native_preflight;
#[cfg(feature = "own-o0-bulk-stream-native-preflight")]
pub use native_preflight::{
    OwnBulkStreamNativePreflight, OwnBulkStreamPartialFault, OwnBulkStreamRegularCase,
    prepare_experimental_own_bulk_stream_native_preflight,
};

#[cfg(feature = "own-o0-bulk-stream-validate-preflight")]
pub use native_preflight::{OwnBulkStreamValidateObservation, OwnBulkStreamValidatePhase};
