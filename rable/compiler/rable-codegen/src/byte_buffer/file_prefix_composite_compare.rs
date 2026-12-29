//! Fallible comparison of one finite supplied file-prefix history. This
//! consumes the exact source proof and an internal candidate observation
//! callback, not a purported Ready value or executable authority. It does
//! not establish universal machine refinement or physical I/O correspondence.
use crate::file_prefix_common::check;
use rable_logic::{
    file_prefix_composite::VerifiedFilePrefixComposite,
    file_prefix_composite_reference::{
        CompositeCompletion, CompositeRejected, CompositeReport,
        interpret_verified_file_prefix_composite,
    },
};
use rable_semantics::{
    DescriptorEvent, DescriptorRole, ElfFilePrefixCompositeObservation, FileClosePolicy,
    FileOpenOutcome, FileOpenPolicy, FilePrefixAllocationRole, FilePrefixCompositePolicy,
    FileValidatorRead, FileValidatorReadRole, FileValidatorResponseKind, OpenFailure,
    ResourceFixtureAllocation as A,
    file_prefix_reference::{
        CloseResponse, CloseStatus, Completion, CopyPrefix, Fault, Incomplete, LiveResources,
        OpenOutcome, OpenResponse, ReadResponse, Region, ReleaseOutcome, ReserveOutcome, Schedule,
    },
};

#[derive(Debug, PartialEq, Eq)]
pub(super) enum CompareFailure {
    Policy(&'static str),
    Binding(String),
    ReferenceRejected(CompositeRejected),
    Incomplete(Incomplete),
    Fault(Fault),
    Continuation(String),
    Decoder(String),
    Mismatch(&'static str),
}

impl std::fmt::Display for CompareFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Policy(why) => write!(f, "file prefix comparison policy: {why}"),
            Self::Binding(why) => write!(f, "file prefix comparison binding: {why}"),
            Self::ReferenceRejected(why) => write!(f, "file prefix reference rejected: {why:?}"),
            Self::Incomplete(why) => write!(f, "file prefix reference incomplete: {why:?}"),
            Self::Fault(why) => write!(f, "file prefix reference fault: {why:?}"),
            Self::Continuation(why) => write!(f, "file prefix continuation failed: {why}"),
            Self::Decoder(why) => write!(f, "file prefix decoder rejected: {why}"),
            Self::Mismatch(why) => write!(f, "file prefix comparison mismatch: {why}"),
        }
    }
}

type R<T> = Result<T, CompareFailure>;

#[derive(Debug)]
pub(super) struct Matched {
    pub(super) reference: CompositeReport,
    pub(super) actual: ElfFilePrefixCompositeObservation,
    pub(super) exit: u8,
}

fn need(condition: bool, why: &'static str) -> R<()> {
    if condition {
        Ok(())
    } else {
        Err(CompareFailure::Mismatch(why))
    }
}

fn validate_policy(proof: &VerifiedFilePrefixComposite, p: FilePrefixCompositePolicy<'_>) -> R<()> {
    let n = check(proof).map_err(CompareFailure::Binding)?.limit;
    if p.max_bytes != n || n > 16 {
        return Err(CompareFailure::Policy("bound differs from exact candidate"));
    }
    let k = if n == 0 { 2 } else { 3 };
    if p.allocations.len() > k || p.reads.len() > 17 {
        return Err(CompareFailure::Policy("supplied schedule exceeds bound"));
    }
    let mut supplied = 0usize;
    for read in p.reads {
        if let FileValidatorRead::Data(bytes) = read {
            supplied = supplied
                .checked_add(bytes.len())
                .ok_or(CompareFailure::Policy("supplied data extent overflow"))?;
            if bytes.is_empty() || supplied > 17 {
                return Err(CompareFailure::Policy(
                    "supplied data outside bounded profile",
                ));
            }
        }
    }
    Ok(())
}

fn reserve(allocations: &[A], index: usize) -> ReserveOutcome {
    match allocations.get(index) {
        Some(A::Available) => ReserveOutcome::Available,
        Some(A::Denied) => ReserveOutcome::Denied,
        None => ReserveOutcome::Unknown,
    }
}

fn reference_reads<'a>(reads: &[FileValidatorRead<'a>]) -> Vec<ReadResponse<'a>> {
    reads
        .iter()
        .map(|r| match r {
            FileValidatorRead::Data(bytes) => ReadResponse::Data(bytes),
            FileValidatorRead::Eof => ReadResponse::Eof,
            FileValidatorRead::Error => ReadResponse::Error,
        })
        .collect()
}

fn reference_schedule<'a>(
    p: FilePrefixCompositePolicy<'_>,
    reads: &'a [ReadResponse<'a>],
) -> Schedule<'a> {
    Schedule {
        path_reserve: reserve(p.allocations, 0),
        open: match p.open {
            FileOpenPolicy::Opened => OpenResponse::Opened,
            FileOpenPolicy::Deny(_) => OpenResponse::Denied,
        },
        // Zero-capacity main reservation consumes no positive response.
        main_reserve: if p.max_bytes == 0 {
            ReserveOutcome::Available
        } else {
            reserve(p.allocations, 1)
        },
        probe_reserve: reserve(p.allocations, if p.max_bytes == 0 { 1 } else { 2 }),
        reads,
        close: match p.close {
            FileClosePolicy::Closed => CloseResponse::Closed,
            FileClosePolicy::Error => CloseResponse::Error,
        },
        release: ReleaseOutcome::Released,
    }
}

// Test-only observation of source failure classes is also useful to the
// existing literal QA on malformed schedules. This does not authorize a
// decoder callback; compare_complete separately validates policy and result.
pub(super) fn reference(
    proof: &VerifiedFilePrefixComposite,
    p: FilePrefixCompositePolicy<'_>,
) -> R<CompositeReport> {
    let reads = reference_reads(p.reads);
    interpret_verified_file_prefix_composite(proof, reference_schedule(p, &reads), 100_000)
        .map_err(CompareFailure::ReferenceRejected)
}

fn packed_prefix(bytes: &[u8]) -> R<CopyPrefix> {
    let mut lanes = [0u8; 16];
    let active = lanes
        .get_mut(..bytes.len())
        .ok_or(CompareFailure::Mismatch("source active prefix exceeds 16"))?;
    active.copy_from_slice(bytes);
    Ok(CopyPrefix {
        lo: u64::from_le_bytes(
            lanes[..8]
                .try_into()
                .map_err(|_| CompareFailure::Mismatch("low lane extent"))?,
        ),
        hi: u64::from_le_bytes(
            lanes[8..]
                .try_into()
                .map_err(|_| CompareFailure::Mismatch("high lane extent"))?,
        ),
        used: bytes.len() as u64,
    })
}

// Exact descriptor chronology of the fixed ordinary runtime: early failure
// drops acquired descriptors in reverse declaration order. After the final
// explicit directory/probe closes both are consumed even on error; readable
// is consumed as the final cleanup/ordinary close.
fn expected_descriptors(p: FilePrefixCompositePolicy<'_>) -> Vec<DescriptorEvent> {
    use DescriptorRole::{Directory, Probe, Readable};
    use OpenFailure::*;
    if p.allocations.first() != Some(&A::Available) {
        return vec![];
    }
    let acquired: &[DescriptorRole] = match p.open {
        FileOpenPolicy::Deny(ProbeOpen) => &[],
        FileOpenPolicy::Deny(
            ProbeStat
            | ProbeMissingMask
            | ProbeNotRegular
            | ProbeFilesystem
            | ProbeUnsupportedFilesystem
            | DirectoryOpen,
        ) => &[Probe],
        FileOpenPolicy::Deny(DirectoryFilesystem | DirectoryWrongFilesystem | ReadableOpen) => {
            &[Probe, Directory]
        }
        _ => &[Probe, Directory, Readable],
    };
    let mut result: Vec<_> = acquired
        .iter()
        .copied()
        .map(DescriptorEvent::Acquired)
        .collect();
    match p.open {
        FileOpenPolicy::Opened | FileOpenPolicy::Deny(DirectoryClose | ProbeClose) => {
            result.extend([
                DescriptorEvent::Released {
                    role: Directory,
                    success: p.open != FileOpenPolicy::Deny(DirectoryClose),
                },
                DescriptorEvent::Released {
                    role: Probe,
                    success: p.open != FileOpenPolicy::Deny(ProbeClose),
                },
                DescriptorEvent::Released {
                    role: Readable,
                    success: p.open != FileOpenPolicy::Opened || p.close == FileClosePolicy::Closed,
                },
            ]);
        }
        _ => {
            result.extend(
                acquired
                    .iter()
                    .rev()
                    .map(|&role| DescriptorEvent::Released {
                        role,
                        success: true,
                    }),
            );
        }
    }
    result
}

fn complete_exit(want: &CompositeReport, n: u64) -> R<u8> {
    let report = &want.acquisition;
    match &want.completion {
        CompositeCompletion::Application(status) => {
            let main = report
                .main_prefix
                .as_ref()
                .ok_or(CompareFailure::Mismatch("Ready lacks source main prefix"))?;
            let packed = packed_prefix(&main.bytes)?;
            need(
                main.capacity == n && packed.used <= n,
                "Ready source extent",
            )?;
            need(
                report.completion == Completion::Ready(packed),
                "Ready lanes differ from literal packed prefix",
            )?;
            need(
                want.helper_calls == 1
                    && want.helper_input == Some(packed)
                    && report.copied_before_cleanup
                    && report.close == Some(CloseStatus::Closed),
                "Ready source call, copy or close differs",
            )?;
            let value = status.value();
            need(
                value <= 127,
                "source helper value outside application domain",
            )?;
            Ok(value)
        }
        CompositeCompletion::Transport(status) => {
            let value = status.tagged_code();
            // The exact fixed valid pathname has no ordinary invalid-path
            // trajectory. Reject a mismatch, not a synthetic transport success.
            need(
                value != 134 && (130..=135).contains(&value),
                "unexpected fixed-path source transport",
            )?;
            need(
                report.completion == Completion::Failed(value - 128)
                    && want.helper_calls == 0
                    && want.helper_input.is_none(),
                "transport source failure or helper presence differs",
            )?;
            Ok(value)
        }
        CompositeCompletion::AcquisitionIncomplete(reason) => {
            Err(CompareFailure::Incomplete(*reason))
        }
        CompositeCompletion::AcquisitionFault(reason) => Err(CompareFailure::Fault(*reason)),
        CompositeCompletion::ContinuationError(reason) => {
            Err(CompareFailure::Continuation(format!("{reason:?}")))
        }
    }
}

fn compare_decoded(
    want: &CompositeReport,
    actual: &ElfFilePrefixCompositeObservation,
    p: FilePrefixCompositePolicy<'_>,
    exit: u8,
) -> R<()> {
    let report = &want.acquisition;
    need(
        report.live_resources
            == LiveResources {
                path: false,
                main: false,
                probe: false,
                files: 0,
            },
        "source completion retained resources",
    )?;
    need(
        (actual.file.elf.exit_arg, actual.file.elf.exit) == (u64::from(exit), exit),
        "full decoded exit",
    )?;
    match (&want.completion, actual.helper) {
        (CompositeCompletion::Application(status), Some(call)) => {
            let packed = want
                .helper_input
                .ok_or(CompareFailure::Mismatch("missing source helper words"))?;
            need(
                (call.lo, call.hi, call.used) == (packed.lo, packed.hi, packed.used),
                "actual helper arguments",
            )?;
            need(
                (call.status, call.value) == (0, u64::from(status.value())),
                "actual helper return",
            )?;
        }
        (CompositeCompletion::Transport(_), None) => (),
        _ => return Err(CompareFailure::Mismatch("ordinary actual helper presence")),
    }
    match (&report.open, &actual.file.open) {
        (None, None) => (),
        (Some(w), Some(g)) => {
            let outcome = match (w.outcome, p.open) {
                (OpenOutcome::Opened, FileOpenPolicy::Opened) => FileOpenOutcome::Opened,
                (OpenOutcome::Denied, FileOpenPolicy::Deny(stage)) => {
                    FileOpenOutcome::Denied(stage)
                }
                _ => {
                    return Err(CompareFailure::Mismatch(
                        "source open result differs from supplied policy",
                    ));
                }
            };
            need(
                g.path == w.path && g.path == b"input.txt" && g.outcome == outcome,
                "actual open path or result",
            )?;
        }
        _ => return Err(CompareFailure::Mismatch("actual open presence")),
    }
    need(
        actual.file.close
            == report.close.map(|c| match c {
                CloseStatus::Closed => FileClosePolicy::Closed,
                CloseStatus::Error => FileClosePolicy::Error,
            }),
        "actual consuming close",
    )?;
    need(
        actual.file.descriptors == expected_descriptors(p),
        "actual descriptor acquisition/release order or result",
    )?;
    let used = report.reads_consumed;
    let unused = p
        .reads
        .len()
        .checked_sub(used)
        .ok_or(CompareFailure::Mismatch("source read schedule extent"))?;
    need(
        actual.file.reads.len() == report.reads.len()
            && actual.file.reads.len() == used
            && actual.file.reads_consumed == used
            && actual.file.unused_reads == unused
            && report.unused_reads == unused,
        "actual read count or unused suffix",
    )?;
    let (mut main, mut probe) = (Vec::new(), Vec::new());
    for (got, w) in actual.file.reads.iter().zip(&report.reads) {
        let (role, prefix) = match w.region {
            Region::Main => (FileValidatorReadRole::Main, &mut main),
            Region::Probe => (FileValidatorReadRole::Probe, &mut probe),
        };
        let response = match w.status {
            0 => FileValidatorResponseKind::Data,
            1 => FileValidatorResponseKind::Eof,
            2 => FileValidatorResponseKind::Error,
            _ => return Err(CompareFailure::Mismatch("unexpected source read status")),
        };
        need(
            got.role == role
                && got.offset == prefix.len() as u64
                && (got.requested, got.actual) == (w.requested, w.actual)
                && got.response == response,
            "actual read role/offset/request/transfer/reply",
        )?;
        prefix.extend_from_slice(&w.bytes);
        need(
            got.prefix_after == *prefix,
            "actual initialized bytes after read",
        )?;
    }
    let source_main = report
        .main_prefix
        .as_ref()
        .map_or(&[][..], |s| s.bytes.as_slice());
    let source_probe = report
        .probe_prefix
        .as_ref()
        .map_or(&[][..], |s| s.bytes.as_slice());
    need(
        main == source_main && probe == source_probe,
        "actual full initialized main/probe prefix",
    )?;

    let mut allocation_rows = Vec::new();
    for (role, size, reserved) in [
        (FilePrefixAllocationRole::Path, 9, report.path_reserved),
        (
            FilePrefixAllocationRole::Main,
            p.max_bytes,
            report.main_reserved,
        ),
        (FilePrefixAllocationRole::Probe, 1, report.probe_reserved),
    ] {
        if size == 0 {
            need(
                reserved != Some(false),
                "zero-capacity source reserve denial",
            )?;
        } else if let Some(ok) = reserved {
            allocation_rows.push((role, size, if ok { A::Available } else { A::Denied }));
        }
    }
    let used = allocation_rows.len();
    let unused = p
        .allocations
        .len()
        .checked_sub(used)
        .ok_or(CompareFailure::Mismatch("source allocation extent"))?;
    need(
        actual
            .allocations
            .iter()
            .map(|r| (r.role, r.size, r.response))
            .eq(allocation_rows),
        "actual allocation role/size/result",
    )?;
    need(
        actual.allocations_consumed == used && actual.unused_allocations == unused,
        "actual allocation count or unused suffix",
    )?;
    need(
        actual
            .allocations
            .iter()
            .map(|r| r.response)
            .eq(p.allocations.iter().take(used).copied()),
        "actual allocation replies differ from supplied schedule",
    )?;
    Ok(())
}

/// Compare one explicitly supplied bounded history. Nonordinary source
/// outcomes are typed errors before the candidate decoder is called.
/// Complete matches are observation data only; callers separately own any
/// representative schedule selection and physical/public admission decision.
pub(super) fn compare_complete<'a>(
    proof: &VerifiedFilePrefixComposite,
    p: FilePrefixCompositePolicy<'a>,
    observe: impl FnOnce(
        FilePrefixCompositePolicy<'a>,
    ) -> Result<ElfFilePrefixCompositeObservation, String>,
) -> R<Matched> {
    validate_policy(proof, p)?;
    let want = reference(proof, p)?;
    let exit = complete_exit(&want, p.max_bytes)?;
    let actual = observe(p).map_err(CompareFailure::Decoder)?;
    compare_decoded(&want, &actual, p, exit)?;
    Ok(Matched {
        reference: want,
        actual,
        exit,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_descriptor_order_distinguishes_explicit_close_failure_from_early_drop() {
        use DescriptorRole::{Directory, Probe, Readable};
        let p = FilePrefixCompositePolicy {
            max_bytes: 1,
            open: FileOpenPolicy::Deny(OpenFailure::DirectoryClose),
            reads: &[],
            close: FileClosePolicy::Error,
            allocations: &[A::Available; 3],
        };
        assert_eq!(
            expected_descriptors(p),
            [
                DescriptorEvent::Acquired(Probe),
                DescriptorEvent::Acquired(Directory),
                DescriptorEvent::Acquired(Readable),
                DescriptorEvent::Released {
                    role: Directory,
                    success: false
                },
                DescriptorEvent::Released {
                    role: Probe,
                    success: true
                },
                DescriptorEvent::Released {
                    role: Readable,
                    success: true
                },
            ]
        );
        assert_eq!(
            expected_descriptors(FilePrefixCompositePolicy {
                open: FileOpenPolicy::Deny(OpenFailure::ReadableStat),
                ..p
            }),
            [
                DescriptorEvent::Acquired(Probe),
                DescriptorEvent::Acquired(Directory),
                DescriptorEvent::Acquired(Readable),
                DescriptorEvent::Released {
                    role: Readable,
                    success: true
                },
                DescriptorEvent::Released {
                    role: Directory,
                    success: true
                },
                DescriptorEvent::Released {
                    role: Probe,
                    success: true
                },
            ]
        );
    }
}
