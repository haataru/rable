//! Independent source-bound comparison for the private path image transcript.
//! This accepts neither a precomputed expected trace nor a native admission
//! token. Actual CPU/link/allocator provenance is a separate necessary gate.
use super::{PathBufferEvaluationError, PathImageEvaluationError, VerifiedPathImage};
use rable_semantics::{
    DescriptorEvent as D, DescriptorRole as R, FileClosePolicy, FileOpenOutcome, FileOpenPolicy,
    OpenFailure, PathPairClassification, PathPairStartObservation,
    path_file_report_reference as reference, path_image_transport as actual,
};

fn require(equal: bool, what: &str) -> Result<(), String> {
    if equal {
        Ok(())
    } else {
        Err(format!("path image differs: {what}"))
    }
}
fn close(c: FileClosePolicy) -> reference::Close {
    match c {
        FileClosePolicy::Closed => reference::Close::Closed,
        FileClosePolicy::Error => reference::Close::Error,
    }
}
fn read_terminal(t: actual::PathImageInputTerminal) -> reference::InputTerminal {
    match t {
        actual::PathImageInputTerminal::Eof => reference::InputTerminal::Eof,
        actual::PathImageInputTerminal::Error => reference::InputTerminal::Error,
        actual::PathImageInputTerminal::TooLong => reference::InputTerminal::TooLong,
    }
}
fn write_terminal(t: actual::PathImageOutputTerminal) -> reference::OutputTerminal {
    match t {
        actual::PathImageOutputTerminal::Complete => reference::OutputTerminal::Complete,
        actual::PathImageOutputTerminal::Zero => reference::OutputTerminal::ZeroProgress,
        actual::PathImageOutputTerminal::Error => reference::OutputTerminal::Error,
    }
}
fn write_reply(w: actual::PathImageWrite) -> reference::Write {
    match w {
        actual::PathImageWrite::Progress(n) => reference::Write::Progress(n),
        actual::PathImageWrite::Zero => reference::Write::ZeroProgress,
        actual::PathImageWrite::Error => reference::Write::Error,
    }
}
fn create(c: actual::PathWriterCreate) -> reference::CreateNew {
    match c {
        actual::PathWriterCreate::Created => reference::CreateNew::Created,
        actual::PathWriterCreate::Exists => reference::CreateNew::Exists,
        actual::PathWriterCreate::Denied => reference::CreateNew::Denied,
        actual::PathWriterCreate::CreatedRejected(_) => reference::CreateNew::CreatedRejected,
    }
}
fn stage(s: reference::Stage) -> actual::PathImageStage {
    match s {
        reference::Stage::ReadOpen => actual::PathImageStage::ReadOpen,
        reference::Stage::Read => actual::PathImageStage::Read,
        reference::Stage::ReaderClose => actual::PathImageStage::ReaderClose,
        reference::Stage::CreateNew => actual::PathImageStage::CreateNew,
        reference::Stage::Write => actual::PathImageStage::Write,
        reference::Stage::WriterClose => actual::PathImageStage::WriterClose,
    }
}
fn release(role: R, success: bool) -> D {
    D::Released { role, success }
}
/// The ordinary path model projects open failure reasons to denial. Keep
/// their exact descriptor histories here as a separate independent oracle.
fn descriptors(open: Option<FileOpenOutcome>, closed: Option<FileClosePolicy>) -> Vec<D> {
    use OpenFailure::*;
    let mut trace = vec![];
    let Some(open) = open else { return trace };
    let failed = match open {
        FileOpenOutcome::Opened => None,
        FileOpenOutcome::Denied(f) => Some(f),
    };
    if failed == Some(ProbeOpen) {
        return trace;
    }
    trace.push(D::Acquired(R::Probe));
    if matches!(
        failed,
        Some(
            ProbeStat
                | ProbeMissingMask
                | ProbeNotRegular
                | ProbeFilesystem
                | ProbeUnsupportedFilesystem
                | DirectoryOpen
        )
    ) {
        trace.push(release(R::Probe, true));
        return trace;
    }
    trace.push(D::Acquired(R::Directory));
    if matches!(
        failed,
        Some(DirectoryFilesystem | DirectoryWrongFilesystem | ReadableOpen)
    ) {
        trace.extend([release(R::Directory, true), release(R::Probe, true)]);
        return trace;
    }
    trace.push(D::Acquired(R::Readable));
    if matches!(
        failed,
        Some(
            ReadableStat
                | ReadableMissingMask
                | ReadableNotRegular
                | ReadableIdentityMismatch
                | ReadableFilesystem
                | ReadableUnsupportedFilesystem
        )
    ) {
        trace.extend([
            release(R::Readable, true),
            release(R::Directory, true),
            release(R::Probe, true),
        ]);
        return trace;
    }
    if failed == Some(DirectoryClose) {
        trace.extend([
            release(R::Directory, false),
            release(R::Probe, true),
            release(R::Readable, true),
        ]);
        return trace;
    }
    trace.push(release(R::Directory, true));
    if failed == Some(ProbeClose) {
        trace.extend([release(R::Probe, false), release(R::Readable, true)]);
        return trace;
    }
    trace.push(release(R::Probe, true));
    if let Some(c) = closed {
        trace.push(release(R::Readable, c == FileClosePolicy::Closed));
    }
    trace
}
fn validate_start(
    policy: actual::PathImageTransportPolicy<'_>,
    observed: &PathPairStartObservation,
) -> Result<(), String> {
    require(
        policy.input.len() <= 4096
            && policy.output.len() <= 4096
            && !policy.input.contains(&0)
            && !policy.output.contains(&0),
        "synthetic argv domain",
    )?;
    let snapshot = |p: &[u8]| {
        let mut bytes = [0; 32];
        let n = p.len().min(32);
        bytes[..n].copy_from_slice(&p[..n]);
        (bytes, p.len().min(33) as u64, (p.len() + 1).min(33))
    };
    let valid = |p: &[u8]| !p.is_empty() && p.len() <= 32 && std::str::from_utf8(p).is_ok();
    let (a, al, ae, b, bl, be, c) = if policy.argc != 3 {
        (
            [0; 32],
            0,
            0,
            [0; 32],
            0,
            0,
            PathPairClassification::WrongArity,
        )
    } else {
        let (a, al, ae) = snapshot(policy.input);
        let (b, bl, be) = snapshot(policy.output);
        let c = if !valid(policy.input) {
            PathPairClassification::InvalidInput
        } else if !valid(policy.output) {
            PathPairClassification::InvalidOutput
        } else if policy.input == policy.output {
            PathPairClassification::SamePath
        } else {
            PathPairClassification::Distinct
        };
        (a, al, ae, b, bl, be, c)
    };
    require(
        observed.argc_ok == (policy.argc == 3)
            && observed.input == a
            && observed.input_len == al
            && observed.input_examined == ae
            && observed.output == b
            && observed.output_len == bl
            && observed.output_examined == be
            && observed.reference_classification == c
            && (1..=4096).contains(&observed.instructions),
        "captured original argv",
    )
}
fn no_effects(o: &actual::PathImageTransportObservation) -> bool {
    o.owner == actual::PathImageOwner::None
        && o.reader_identity.is_none()
        && o.writer_identity.is_none()
        && o.reader_open.is_none()
        && o.reader_descriptors.is_empty()
        && !o.reader_retired
        && !o.writer_retired
        && !o.created
        && o.create.is_none()
        && o.acquired.is_empty()
        && o.input_terminal.is_none()
        && o.input_offset_known
        && o.reads.is_empty()
        && o.reader_close.is_none()
        && o.prepare_input.is_none()
        && o.prepared.is_none()
        && o.words.is_empty()
        && o.staged.is_empty()
        && o.writes.is_empty()
        && o.delivered.is_empty()
        && o.output_terminal.is_none()
        && o.writer_close.is_none()
        && o.consumed_reads == 0
        && o.consumed_writes == 0
}

/// Re-interpret the exact proved source and original synthetic schedule.
/// A successful comparison is a trace agreement only, not a proof of
/// arbitrary native programs, arbitrary filesystem behavior or Linux IO.
pub fn compare_path_image_transport(
    proof: &VerifiedPathImage,
    policy: actual::PathImageTransportPolicy<'_>,
    observed: &actual::PathImageTransportObservation,
) -> Result<(), String> {
    use actual::PathImageTransportStop as Stop;
    validate_start(policy, &observed.start)?;
    require(
        policy.reads.len() <= reference::MAX_READ_REPLIES && policy.writes.len() <= 313,
        "schedule domain",
    )?;
    if policy.argc != 3 {
        return require(
            no_effects(observed)
                && observed.stop == Stop::Returned(141)
                && observed.unused_reads == policy.reads.len()
                && observed.unused_writes == policy.writes.len(),
            "wrong arity/effect-free stop",
        );
    }
    let reads = policy
        .reads
        .iter()
        .map(|r| match r {
            actual::PathImageRead::Data(b) => reference::Read::Data(b),
            actual::PathImageRead::Eof => reference::Read::Eof,
            actual::PathImageRead::Error => reference::Read::Error,
        })
        .collect::<Vec<_>>();
    let writes = policy
        .writes
        .iter()
        .copied()
        .map(write_reply)
        .collect::<Vec<_>>();
    let expected = proof
        .interpret(reference::Schedule {
            input_path: policy.input,
            output_path: policy.output,
            open: policy.open.map(|o| match o {
                FileOpenPolicy::Opened => reference::ReadOpen::Opened,
                FileOpenPolicy::Deny(_) => reference::ReadOpen::Denied,
            }),
            reads: &reads,
            reader_close: policy.reader_close.map(close),
            create: policy.create.map(create),
            writes: &writes,
            writer_close: policy.writer_close.map(close),
        })
        .map_err(|e| format!("path image source proof replay failed: {e:?}"))?;
    let r = &expected.transport;
    let open = match (r.open, policy.open) {
        (None, _) => None,
        (Some(reference::ReadOpen::Opened), Some(FileOpenPolicy::Opened)) => {
            Some(FileOpenOutcome::Opened)
        }
        (Some(reference::ReadOpen::Denied), Some(FileOpenPolicy::Deny(f))) => {
            Some(FileOpenOutcome::Denied(f))
        }
        _ => return Err("path image reference open projection invalid".into()),
    };
    require(
        observed.reader_open == open
            && observed.reader_descriptors == descriptors(open, observed.reader_close)
            && observed.reader_identity
                == (open == Some(FileOpenOutcome::Opened)).then_some(actual::PathImageIdentity {
                    inode: 73,
                    major: 8,
                    minor: 1,
                }),
        "reader exact descriptor/identity",
    )?;
    let create_exact = if r.create.is_some() {
        policy.create
    } else {
        None
    };
    require(
        observed.create == create_exact
            && observed.created == r.created
            && observed.writer_identity
                == r.created.then_some(actual::PathImageIdentity {
                    inode: 149,
                    major: 8,
                    minor: 1,
                }),
        "writer exact create/identity",
    )?;
    let owner = match r.owner {
        reference::Owner::None => actual::PathImageOwner::None,
        reference::Owner::Reader => actual::PathImageOwner::Reader,
        reference::Owner::Writer if r.create == Some(reference::CreateNew::CreatedRejected) => {
            actual::PathImageOwner::WriterPrivate
        }
        reference::Owner::Writer => actual::PathImageOwner::Writer,
    };
    require(
        observed.owner == owner
            && observed.reader_retired == r.reader_retired
            && observed.writer_retired == r.writer_retired
            && observed.reader_close.map(close) == r.reader_close
            && observed.writer_close.map(close) == r.writer_close,
        "descriptor owner/retirement/close",
    )?;
    require(
        observed.acquired == r.acquired
            && observed.input_terminal.map(read_terminal) == r.input_terminal
            && observed.input_offset_known == r.input_offset_known
            && observed.reads.len() == r.reads.len()
            && observed.reads.iter().zip(&r.reads).all(|(a, b)| {
                a.offset == b.offset
                    && a.requested == b.requested
                    && a.probe == b.probe
                    && a.data == b.data
                    && a.terminal.map(read_terminal) == b.terminal
            })
            && observed.consumed_reads == r.consumed_reads
            && policy.reads.len().checked_sub(r.consumed_reads) == Some(observed.unused_reads),
        "exact input prefix/read trace and reply accounting",
    )?;
    require(
        observed.delivered == r.delivered
            && observed.output_terminal.map(write_terminal) == r.output_terminal
            && observed.writes.len() == r.writes.len()
            && observed.writes.iter().zip(&r.writes).all(|(a, b)| {
                a.offset == b.offset
                    && a.requested == b.requested
                    && a.accepted == b.accepted
                    && write_reply(a.reply) == b.reply
            })
            && observed.consumed_writes == r.consumed_writes
            && policy.writes.len().checked_sub(r.consumed_writes) == Some(observed.unused_writes),
        "exact acknowledged output/write trace and reply accounting",
    )?;
    let stop =
        match &r.completion {
            reference::Completion::Returned(0) => Stop::Returned(0),
            reference::Completion::Transport(t) => Stop::Returned(t.code()),
            reference::Completion::Missing(s) => Stop::Missing(stage(*s)),
            reference::Completion::Computation(PathImageEvaluationError::Compile(
                PathBufferEvaluationError::Compiler(code),
            )) if (1..=7).contains(code) => Stop::SourceError(*code),
            // Outer driver has no ordinary recoverable word error. Actual
            // prepare includes internal index zero; only that exact source
            // emitter failure can match a prepare target diagnostic.
            reference::Completion::Computation(PathImageEvaluationError::Emitter {
                index: 0,
                error,
            }) if (1..=5).contains(error) => Stop::TargetError {
                index: None,
                code: *error,
            },
            _ => return Err(
                "path image source replay reached an unadmitted diagnostic or malformed schedule"
                    .into(),
            ),
        };
    require(
        observed.stop == stop,
        "full terminal status/missing boundary",
    )?;
    match &expected.compile {
        None => require(
            !r.computation_attempted
                && observed.prepare_input.is_none()
                && observed.prepared.is_none()
                && observed.words.is_empty()
                && observed.staged.is_empty(),
            "no compiler call before complete acquisition",
        )?,
        Some(c) => {
            require(
                r.computation_attempted
                    && observed.prepare_input
                        == Some(actual::PathImagePrepareInput {
                            words: c.input_words,
                            used: c.input_used,
                        }),
                "actual packed compiler call input",
            )?;
            let p = observed.prepared.ok_or("actual prepare missing")?;
            match stop {
                Stop::SourceError(code) => require(
                    c.error == code
                        && p.code == [0; 4]
                        && p.used == 0
                        && p.total == 0
                        && p.source_error == code
                        && p.target_error == 0
                        && expected.packed.is_none()
                        && observed.words.is_empty()
                        && observed.staged.is_empty(),
                    "source diagnostic with no active prepared output",
                )?,
                Stop::TargetError { index: None, code } => require(
                    c.error == 0
                        && p.code == [0; 4]
                        && p.used == 0
                        && p.total == 0
                        && p.source_error == 0
                        && p.target_error == code
                        && expected.words.len() == 1
                        && expected.words[0].index == 0
                        && expected.words[0].error == code
                        && observed.words.is_empty()
                        && observed.staged.is_empty(),
                    "initial target diagnostic with no outer word calls",
                )?,
                _ => {
                    let packed = expected
                        .packed
                        .ok_or("proved path image packed source missing")?;
                    let bytes = r.proposed.as_ref().ok_or("proved staged image missing")?;
                    let total = bytes.len() as u64;
                    require(
                        c.error == 0
                            && p.code == packed
                            && p.used == c.output_used
                            && p.total == total
                            && p.source_error == 0
                            && p.target_error == 0
                            && r.application_status == Some(0)
                            && observed.words.len() == 39
                            && expected.words.len() == 39
                            && observed.words.iter().zip(&expected.words).all(|(a, b)| {
                                a.index as u64 == b.index
                                    && a.bits == b.bits
                                    && a.total == b.total
                                    && a.source_error == 0
                                    && a.target_error == b.error
                                    && b.error == 0
                            })
                            && &observed.staged == bytes,
                        "exact immutable prepared value and every outer output word",
                    )?;
                }
            }
        }
    }
    Ok(())
}
