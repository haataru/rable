//! Original bounded bulk native preparation only. Hold one exact original
//! image and separately held fixed regular-file inputs; replay every finite
//! model row on the same linked bytes. No command, permission transition,
//! native execution, output path or publication authority.
use super::owner_cutpoints::{History, compare_owner, compare_trace, probes};
use super::{
    Candidate, FUEL, Identity, R, Reply, Retained, Row, compare_report, err, io, read_errors,
    reference_rows,
};
use crate::o0::typed_vector_runtime_binding::{RuntimeCorrespondence, bind_bulk_stream_runtime};
use rable_logic::VerifiedBulkStreamLoop;
use rable_semantics::{
    BulkStdin, BulkStreamPolicy, ElfBulkStreamObservation,
    bulk_stream_reference::{self as source, BulkResponse, Completion, Exit, Fault, Incomplete},
    byte_vec::{ReleaseOutcome, ReserveOutcome},
    stream_machine::{self, BulkTrace, Snapshot},
};
use std::{
    collections::BTreeSet,
    fs::{self, File, OpenOptions},
    io::{Seek, Write},
    os::{
        fd::AsRawFd,
        unix::fs::{FileExt, OpenOptionsExt, PermissionsExt},
    },
    path::PathBuf,
};

/// Derived physical expectation, not a physical result. A normal regular
/// file should service the single available transfer and, for short input,
/// the subsequent EOF. A physical acceptance phase must actually observe
/// the launched image; this report cannot stand in for it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OwnBulkStreamRegularCase {
    pub expected_exit: Exit,
    pub input_bytes: u64,
    pub expected_full_return: u64,
    pub expected_linux_status: u8,
    pub expected_consumed_offset: u64,
    pub modeled_completed_reads: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Case {
    input: Vec<u8>,
    replies: Vec<Reply>,
    exit: Exit,
    used: u64,
}

fn prefix(n: u64) -> Vec<u8> {
    (0..n as usize)
        .map(|i| [0, 255, 42, 128, 17, 1, 254][i % 7])
        .collect()
}
fn regular_cases(n: u64) -> Vec<Case> {
    let full = prefix(n);
    let mut over = full.clone();
    over.push(73); // the extra byte must remain unread
    let mut cases = vec![Case {
        input: over,
        replies: if n == 0 {
            vec![]
        } else {
            vec![Reply::Data(full)]
        },
        exit: Exit::BoundReached,
        used: n,
    }];
    if n > 0 {
        cases.push(Case {
            input: vec![],
            replies: vec![Reply::Eof],
            exit: Exit::Eof,
            used: 0,
        });
    }
    if n > 1 {
        let used = n / 2;
        let short = prefix(used);
        cases.push(Case {
            input: short.clone(),
            replies: vec![Reply::Data(short), Reply::Eof],
            exit: Exit::Eof,
            used,
        });
    }
    cases
}

fn anchor(file: &File) -> PathBuf {
    PathBuf::from(format!("/proc/self/fd/{}", file.as_raw_fd()))
}
struct Input {
    dir: tempfile::TempDir,
    held_dir: File,
    dir_id: Identity,
    file: File,
    id: Identity,
    bytes: Vec<u8>,
}
impl Input {
    fn prepare(bytes: &[u8]) -> R<Self> {
        if bytes.len() as u64 > rable_mir::bulk_stream_loop::MAX_BULK_BYTES + 1 {
            return Err(err("bulk preflight input extent"));
        }
        let dir = tempfile::Builder::new()
            .prefix("rable-bulk-preflight-input-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .map_err(io)?;
        let held_dir = OpenOptions::new()
            .read(true)
            .custom_flags(0o200000 | 0o400000)
            .open(dir.path())
            .map_err(io)?;
        let path = anchor(&held_dir).join("input");
        let mut writer = OpenOptions::new()
            .create_new(true)
            .write(true)
            .mode(0o600)
            .custom_flags(0o400000)
            .open(path.as_path())
            .map_err(io)?;
        writer
            .write_all(bytes)
            .and_then(|_| writer.flush())
            .map_err(io)?;
        writer
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(io)?;
        writer.sync_all().map_err(io)?;
        let id = Identity::of(&writer.metadata().map_err(io)?);
        drop(writer);
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(0o400000 | 0o4000)
            .open(path)
            .map_err(io)?;
        let dir_id = Identity::of(&held_dir.metadata().map_err(io)?);
        let this = Self {
            dir,
            held_dir,
            dir_id,
            file,
            id,
            bytes: bytes.to_vec(),
        };
        this.check()?;
        Ok(this)
    }
    fn check(&self) -> R<()> {
        let dir = self.held_dir.metadata().map_err(io)?;
        let named_dir = fs::symlink_metadata(self.dir.path()).map_err(io)?;
        let held = self.file.metadata().map_err(io)?;
        let named = fs::symlink_metadata(anchor(&self.held_dir).join("input")).map_err(io)?;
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
            || self.id.uid != self.dir_id.uid
            || self.id.dev != self.dir_id.dev
            || self.id.links != 1
            || self.id.len != self.bytes.len() as u64
        {
            return Err(err("bulk preflight held input identity differs"));
        }
        let mut raw = vec![0; self.bytes.len()];
        self.file.read_exact_at(&mut raw, 0).map_err(io)?;
        let mut held = &self.file;
        if raw != self.bytes || held.stream_position().map_err(io)? != 0 {
            return Err(err("bulk preflight input bytes or unused offset differs"));
        }
        let inventory = fs::read_dir(anchor(&self.held_dir))
            .map_err(io)?
            .map(|r| r.map(|e| e.file_name()).map_err(io))
            .collect::<R<BTreeSet<_>>>()?;
        if inventory != [std::ffi::OsString::from("input")].into() {
            return Err(err("bulk preflight input inventory differs"));
        }
        Ok(())
    }
}

#[derive(Debug, Eq, PartialEq)]
struct Evidence {
    reserve: ReserveOutcome,
    replies: Vec<Reply>,
    source: source::Report,
    actual: Result<ElfBulkStreamObservation, String>,
    snapshots: Vec<Snapshot>,
    trace: BulkTrace,
}

/// No caller path, raw executable, generic callback or execution method.
/// The exact original retained image is bound across every ordered finite
/// row and bound-derived fixed regular file input before any future
/// separate native execution policy can evaluate physical readiness.
pub struct OwnBulkStreamNativePreflight<'p> {
    proof: &'p VerifiedBulkStreamLoop,
    runtime: Vec<u8>,
    correspondence: RuntimeCorrespondence,
    image: Retained,
    inputs: Vec<Input>,
    rows: Vec<Evidence>,
    regular_evidence: Vec<Evidence>,
    summaries: Vec<OwnBulkStreamRegularCase>,
}

fn evaluate(
    proof: &VerifiedBulkStreamLoop,
    c: &Candidate<'_>,
    image: &Retained,
    reserve: ReserveOutcome,
    replies: &[Reply],
) -> R<Evidence> {
    image.check()?;
    let n = proof.plan().limit;
    let reads: Vec<BulkResponse<'_>> = replies.iter().map(Reply::source).collect();
    let mut history: History = vec![];
    let source = source::observe_checked_bulk_stream(
        proof.plan(),
        source::Schedule {
            reserve,
            reads: &reads,
            release: ReleaseOutcome::Released,
        },
        65_536,
        &mut |event, prefix| history.push((event, prefix.cloned())),
    )
    .map_err(|why| err(&format!("bulk preflight source rejected: {why:?}")))?;
    let machine: Vec<_> = reads
        .iter()
        .map(|r| match r {
            BulkResponse::Data(bytes) => BulkStdin::Data(bytes),
            BulkResponse::Eof => BulkStdin::Eof,
            BulkResponse::Error => BulkStdin::Error,
        })
        .collect();
    let observed = stream_machine::canonical_bulk_with_trace(
        &image.bytes,
        FUEL,
        BulkStreamPolicy {
            reads: &machine,
            max_bytes: n,
            allow_mmap_at_most: if reserve == ReserveOutcome::Available {
                n
            } else {
                0
            },
        },
        &probes(c)?,
    )?;
    compare_report(&source, &observed.result, &read_errors(&image.bytes)?)?;
    compare_trace(n, &source, &observed.trace)?;
    compare_owner(n, &history, &observed.snapshots)?;
    image.check()?;
    Ok(Evidence {
        reserve,
        replies: replies.to_vec(),
        source,
        actual: observed.result,
        snapshots: observed.snapshots,
        trace: observed.trace,
    })
}

fn collect(
    proof: &VerifiedBulkStreamLoop,
    c: &Candidate<'_>,
    image: &Retained,
    inputs: &[Input],
) -> R<(Vec<Evidence>, Vec<Evidence>, Vec<OwnBulkStreamRegularCase>)> {
    let mut rows = vec![];
    let mut counts = (0, 0, 0);
    for Row {
        reserve,
        replies,
        report,
    } in reference_rows(proof)?
    {
        let actual = evaluate(proof, c, image, reserve, &replies)?;
        if actual.source != report {
            return Err(err(
                "bulk preflight source row differs from exact bounded catalog",
            ));
        }
        match actual.source.completion {
            Completion::Returned(_) => counts.0 += 1,
            Completion::Incomplete(Incomplete::MissingReadResponse) => counts.1 += 1,
            Completion::Fault(Fault::MalformedData { .. }) => counts.2 += 1,
            _ => return Err(err("bulk preflight unsupported modeled outcome")),
        }
        rows.push(actual);
    }
    let n = proof.plan().limit;
    if rows.len() != counts.0 + counts.1 + counts.2
        || (n > 0 && (counts.0 == 0 || counts.1 == 0 || counts.2 != 2))
        || (n == 0 && counts != (2, 0, 0))
    {
        return Err(err("bulk preflight exact model category inventory differs"));
    }
    let cases = regular_cases(n);
    if cases.len() != inputs.len() {
        return Err(err("bulk preflight regular file inventory differs"));
    }
    let mut regular = vec![];
    let mut summaries = vec![];
    for (case, input) in cases.into_iter().zip(inputs) {
        input.check()?;
        if input.bytes != case.input {
            return Err(err(
                "bulk preflight input differs from proof-derived regular file",
            ));
        }
        let evidence = evaluate(proof, c, image, ReserveOutcome::Available, &case.replies)?;
        let actual = evidence.actual.as_ref().map_err(|why| err(why))?;
        let source = &evidence.source;
        if source.completion != Completion::Returned(case.exit)
            || source.owner_live
            || source.returned_length() != Some(case.used)
            || source.total != case.used
            || source
                .prefix
                .as_ref()
                .is_none_or(|p| p.bytes != input.bytes[..case.used as usize])
            || actual.elf.exit_arg != case.used
            || actual.elf.exit != case.used as u8
            || evidence.trace.pending.is_some()
            || evidence.trace.total != case.used
            || evidence.trace.reads.len() != case.replies.len()
        {
            return Err(err(
                "bulk preflight physical expectation source/decoded prefix differs",
            ));
        }
        summaries.push(OwnBulkStreamRegularCase {
            expected_exit: case.exit,
            input_bytes: input.id.len,
            expected_full_return: actual.elf.exit_arg,
            expected_linux_status: actual.elf.exit,
            expected_consumed_offset: evidence.trace.total,
            modeled_completed_reads: evidence.trace.reads.len(),
        });
        regular.push(evidence);
        input.check()?;
    }
    Ok((rows, regular, summaries))
}

fn inventory(image: &Retained, inputs: &[Input]) -> R<()> {
    image.check()?;
    let mut ids = BTreeSet::from([
        (image.id.dev, image.id.ino),
        (image.dir_id.dev, image.dir_id.ino),
    ]);
    if ids.len() != 2 {
        return Err(err("bulk preflight image aliases directory"));
    }
    for i in inputs {
        i.check()?;
        if !ids.insert((i.id.dev, i.id.ino)) || !ids.insert((i.dir_id.dev, i.dir_id.ino)) {
            return Err(err("bulk preflight held artifacts alias"));
        }
    }
    Ok(())
}

pub fn prepare_experimental_own_bulk_stream_native_preflight(
    proof: &VerifiedBulkStreamLoop,
) -> R<OwnBulkStreamNativePreflight<'_>> {
    let c = Candidate::build(proof)?;
    let runtime = crate::buffer_link::compile_stream_runtime()?;
    let image = Retained::link(&c, &runtime)?;
    let correspondence = bind_bulk_stream_runtime(&runtime, &image.bytes)?;
    let inputs = regular_cases(proof.plan().limit)
        .iter()
        .map(|c| Input::prepare(&c.input))
        .collect::<R<Vec<_>>>()?;
    inventory(&image, &inputs)?;
    let (rows, regular_evidence, summaries) = collect(proof, &c, &image, &inputs)?;
    let this = OwnBulkStreamNativePreflight {
        proof,
        runtime,
        correspondence,
        image,
        inputs,
        rows,
        regular_evidence,
        summaries,
    };
    this.replay_preflight(proof)?;
    Ok(this)
}

impl OwnBulkStreamNativePreflight<'_> {
    /// Count of completed/missing/malformed finite catalog rows, not native
    /// observations nor an exhaustive arbitrary partition theorem.
    pub fn modeled_row_counts(&self) -> (usize, usize, usize) {
        self.rows
            .iter()
            .fold((0, 0, 0), |(a, b, c), row| match row.source.completion {
                Completion::Returned(_) => (a + 1, b, c),
                Completion::Incomplete(Incomplete::MissingReadResponse) => (a, b + 1, c),
                Completion::Fault(Fault::MalformedData { .. }) => (a, b, c + 1),
                _ => (a, b, c),
            })
    }

    pub fn regular_file_expectations(&self) -> &[OwnBulkStreamRegularCase] {
        &self.summaries
    }

    /// Replay from the original proof and same held bytes; leaves all files
    /// nonexecuting and all input offsets unused.
    pub fn replay_preflight(&self, proof: &VerifiedBulkStreamLoop) -> R<()> {
        if !std::ptr::eq(proof, self.proof) {
            return Err(err("bulk native preflight detached original proof"));
        }
        inventory(&self.image, &self.inputs)?;
        let c = Candidate::build(proof)?;
        c.validate_fixed_runtime(&self.runtime)?;
        c.bind_linked_image(&self.image.bytes)?;
        if bind_bulk_stream_runtime(&self.runtime, &self.image.bytes)? != self.correspondence {
            return Err(err("bulk preflight fixed runtime drift"));
        }
        let (rows, regular, summaries) = collect(proof, &c, &self.image, &self.inputs)?;
        if rows != self.rows || regular != self.regular_evidence || summaries != self.summaries {
            return Err(err("bulk preflight same-image ordered replay differs"));
        }
        inventory(&self.image, &self.inputs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn preflight_refuses_input_offset_alias_and_equal_bytes_replacement() {
        let input = Input::prepare(&[0, 255, 73]).unwrap();
        let path = anchor(&input.held_dir).join("input");
        fs::hard_link(&path, input.dir.path().join("alias")).unwrap();
        assert!(input.check().is_err());
        fs::remove_file(input.dir.path().join("alias")).unwrap();
        input.check().unwrap();
        let mut file = &input.file;
        file.seek(std::io::SeekFrom::Start(1)).unwrap();
        assert!(input.check().is_err());
        file.seek(std::io::SeekFrom::Start(0)).unwrap();
        input.check().unwrap();
        fs::rename(&path, input.dir.path().join("original")).unwrap();
        fs::write(&path, [0, 255, 73]).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
        assert!(input.check().is_err());
    }
}
