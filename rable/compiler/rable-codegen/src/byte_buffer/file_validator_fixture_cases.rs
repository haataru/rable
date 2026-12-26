//! Independent model-only acceptance of the fixed checked File source.
//! Separate child regression uses only the same held checked image and scratch files.
use super::{PreparedFixture, prepare_fixture};

#[path = "file_validator_fixture_native.rs"]
mod native;
use rable_logic::verify_file_validator;
use rable_mir::file_validator::{FileValidatorPlan, lower_source};
use rable_semantics::{
    DescriptorEvent, DescriptorRole, ElfFileValidatorObservation, FileClosePolicy, FileOpenOutcome,
    FileOpenPolicy, FileValidatorPolicy, FileValidatorRead, FileValidatorReadRole,
    FileValidatorResponseKind, OpenFailure,
    file_validator_reference::{
        CloseResponse, CloseStatus, LiveResources, OpenOutcome, OpenResponse, ReadResponse, Region,
        ReleaseOutcome, ReserveOutcome, Schedule, run_checked_file_validator,
    },
};

const SOURCE: &str =
    include_str!("../../../rable-mir/tests/fixtures/byte-buffer/file-validator.rb");

fn source_plan(n: u64) -> FileValidatorPlan {
    // Modify only the explicit shared bound in the actual fixture source.
    // The checked parser still validates every role, operation and clause.
    assert!([0, 4, 4096].contains(&n));
    let source = SOURCE.replace("4096", &n.to_string());
    let plan = lower_source(&rable_syntax::parse(&source).unwrap()).unwrap();
    assert_eq!(plan.path, b"input.txt");
    assert_eq!(plan.limit, n);
    plan
}

fn policy<'a>(n: u64, reads: &'a [FileValidatorRead<'a>]) -> FileValidatorPolicy<'a> {
    FileValidatorPolicy {
        max_bytes: n,
        open: FileOpenPolicy::Opened,
        reads,
        close: FileClosePolicy::Closed,
        allow_mmap_at_most: 4096,
    }
}

fn reserve(capacity: u64, limit: u64) -> ReserveOutcome {
    if capacity <= limit {
        ReserveOutcome::Available
    } else {
        ReserveOutcome::Denied
    }
}

fn reference_reads<'a>(reads: &[FileValidatorRead<'a>]) -> Vec<ReadResponse<'a>> {
    reads
        .iter()
        .map(|read| match read {
            FileValidatorRead::Data(bytes) => ReadResponse::Data(bytes),
            FileValidatorRead::Eof => ReadResponse::Eof,
            FileValidatorRead::Error => ReadResponse::Error,
        })
        .collect()
}

fn reference_schedule<'a>(
    p: FileValidatorPolicy<'_>,
    reads: &'a [ReadResponse<'a>],
) -> Schedule<'a> {
    Schedule {
        path_reserve: reserve(9, p.allow_mmap_at_most),
        open: match p.open {
            FileOpenPolicy::Opened => OpenResponse::Opened,
            FileOpenPolicy::Deny(_) => OpenResponse::Denied,
        },
        main_reserve: reserve(p.max_bytes, p.allow_mmap_at_most),
        probe_reserve: reserve(1, p.allow_mmap_at_most),
        reads,
        close: match p.close {
            FileClosePolicy::Closed => CloseResponse::Closed,
            FileClosePolicy::Error => CloseResponse::Error,
        },
        release: ReleaseOutcome::Released,
    }
}

fn descriptor_lifecycle(p: FileValidatorPolicy<'_>, actual: &ElfFileValidatorObservation) {
    use DescriptorRole::{Directory, Probe, Readable};
    use OpenFailure::*;
    // Each expected acquired role is determined by the selected abstract
    // open stage, not by inspecting the machine traces or its codegen.
    let expected: &[DescriptorRole] = if p.allow_mmap_at_most < 9 {
        &[]
    } else {
        match p.open {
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
        }
    };
    let mut acquired = Vec::new();
    let mut live = Vec::new();
    for event in &actual.descriptors {
        match *event {
            DescriptorEvent::Acquired(role) => {
                assert!(!acquired.contains(&role));
                acquired.push(role);
                live.push(role);
            }
            DescriptorEvent::Released { role, success } => {
                let slot = live
                    .iter()
                    .position(|&id| id == role)
                    .expect("release without acquired live descriptor");
                live.remove(slot);
                let expected_failure = matches!(
                    (p.open, role),
                    (FileOpenPolicy::Deny(DirectoryClose), Directory)
                        | (FileOpenPolicy::Deny(ProbeClose), Probe)
                ) || (p.open == FileOpenPolicy::Opened
                    && role == Readable
                    && p.close == FileClosePolicy::Error);
                assert_eq!(success, !expected_failure);
            }
        }
    }
    assert_eq!(acquired, expected);
    assert!(live.is_empty());
    if p.allow_mmap_at_most >= 9 && p.open == FileOpenPolicy::Opened {
        assert_eq!(
            actual.descriptors,
            [
                DescriptorEvent::Acquired(Probe),
                DescriptorEvent::Acquired(Directory),
                DescriptorEvent::Acquired(Readable),
                DescriptorEvent::Released {
                    role: Directory,
                    success: true
                },
                DescriptorEvent::Released {
                    role: Probe,
                    success: true
                },
                DescriptorEvent::Released {
                    role: Readable,
                    success: p.close == FileClosePolicy::Closed
                },
            ]
        );
    }
}

fn compare(
    plan: &FileValidatorPlan,
    p: FileValidatorPolicy<'_>,
    actual: &ElfFileValidatorObservation,
    literal_exit: u8,
) {
    let reads = reference_reads(p.reads);
    let reference =
        run_checked_file_validator(plan, reference_schedule(p, &reads), 100_000).unwrap();
    assert_eq!(reference.returned(), Some(literal_exit));
    assert_eq!(
        reference.live_resources,
        LiveResources {
            path: false,
            main: false,
            probe: false,
            files: 0
        }
    );
    assert_eq!(actual.elf.exit_arg, u64::from(literal_exit));
    assert_eq!(actual.elf.exit, literal_exit);
    match (&reference.open, &actual.open) {
        (None, None) => (),
        (Some(want), Some(got)) => {
            assert_eq!(got.path, want.path);
            assert_eq!(got.path, b"input.txt");
            assert_eq!(
                got.outcome,
                match (want.outcome, p.open) {
                    (OpenOutcome::Opened, FileOpenPolicy::Opened) => FileOpenOutcome::Opened,
                    (OpenOutcome::Denied, FileOpenPolicy::Deny(stage)) =>
                        FileOpenOutcome::Denied(stage),
                    _ => panic!("inconsistent independent reference open response"),
                }
            );
        }
        _ => panic!("open event presence differs from reference"),
    }
    assert_eq!(
        actual.close,
        reference.close.map(|c| match c {
            CloseStatus::Closed => FileClosePolicy::Closed,
            CloseStatus::Error => FileClosePolicy::Error,
        })
    );
    assert_eq!(actual.reads.len(), reference.reads.len());
    assert_eq!(actual.reads_consumed, reference.reads.len());
    assert_eq!(actual.unused_reads, p.reads.len() - reference.reads.len());
    let mut main = Vec::new();
    let mut probe = Vec::new();
    for (got, want) in actual.reads.iter().zip(&reference.reads) {
        let prefix = match want.region {
            Region::Main => {
                assert_eq!(got.role, FileValidatorReadRole::Main);
                &mut main
            }
            Region::Probe => {
                assert_eq!(got.role, FileValidatorReadRole::Probe);
                &mut probe
            }
        };
        assert_eq!(got.offset, prefix.len() as u64);
        assert_eq!(got.requested, want.requested);
        assert_eq!(got.actual, want.actual);
        assert_eq!(
            got.response,
            match want.status {
                0 => FileValidatorResponseKind::Data,
                1 => FileValidatorResponseKind::Eof,
                2 => FileValidatorResponseKind::Error,
                _ => panic!("unexpected independent reference read status"),
            }
        );
        prefix.extend_from_slice(&want.bytes);
        assert_eq!(got.prefix_after.as_slice(), prefix.as_slice());
    }
    if let Some(prefix) = reference.main_prefix {
        assert_eq!(main, prefix.bytes);
    } else {
        assert!(main.is_empty());
    }
    if let Some(prefix) = reference.probe_prefix {
        assert_eq!(probe, prefix.bytes);
    } else {
        assert!(probe.is_empty());
    }
    // Decoded environment additionally rejects any live allocation or
    // descriptor at normal exit. Its observations do not expose source
    // owner identities or prove host memory trace equivalence.
    descriptor_lifecycle(p, actual);
}

#[test]
fn private_closed_file_validator_zero_bound_probe_and_literal_transcripts() {
    use FileValidatorRead::{Data, Eof, Error};
    let plan = source_plan(0);
    let proof = verify_file_validator(&plan).unwrap();
    let fixture = prepare_fixture(&proof).unwrap();
    for (reply, expected) in [(Eof, 0), (Error, 2), (Data(b"x"), 4)] {
        let reads = [reply, Eof]; // explicitly unused suffix
        for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
            let p = FileValidatorPolicy {
                close,
                ..policy(0, &reads)
            };
            compare(
                &plan,
                p,
                &fixture.observe(p).unwrap(),
                if close == FileClosePolicy::Error {
                    7
                } else {
                    expected
                },
            );
        }
    }

    let plan = source_plan(4);
    let proof = verify_file_validator(&plan).unwrap();
    let fixture = prepare_fixture(&proof).unwrap();
    let cases: [(&[FileValidatorRead<'_>], u8); 7] = [
        (&[Data(b"\xf0"), Data(b"\x9f\x98"), Data(b"\x80"), Eof], 0),
        (&[Data(b"a\0"), Data(b"b"), Eof], 0),
        (&[Data(b"\xed"), Data(b"\xa0\x80"), Eof], 1),
        (&[Data(b"ab\xe2\x82"), Eof], 1),
        (&[Data(b"\xff"), Error], 2),
        (&[Data(b"ab\xe2\x82"), Data(b"\xac")], 4),
        (&[Data(b"abcd"), Error], 2),
    ];
    for (responses, expected) in cases {
        let mut reads = responses.to_vec();
        reads.push(Eof);
        for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
            let p = FileValidatorPolicy {
                close,
                ..policy(4, &reads)
            };
            compare(
                &plan,
                p,
                &fixture.observe(p).unwrap(),
                if close == FileClosePolicy::Error {
                    7
                } else {
                    expected
                },
            );
        }
    }
}

#[test]
fn private_closed_file_validator_open_stages_allocation_denial_and_maximum_progress() {
    let plan = source_plan(4096);
    let proof = verify_file_validator(&plan).unwrap();
    let fixture = prepare_fixture(&proof).unwrap();
    check_maximum_model_gate(&plan, &fixture);
}

// The physical child must repeat this exact comparison on the same held
// image it will execute, not trust another test's independently linked image.
fn check_maximum_model_gate(plan: &FileValidatorPlan, fixture: &PreparedFixture<'_>) {
    use FileValidatorRead::{Data, Eof};
    assert_eq!(plan.limit, 4096);
    // This profile has a deterministic per-map threshold, not an arbitrary
    // allocation script. With path capacity 9 and probe capacity 1, an
    // independently denied probe after successful main cannot be realized.
    for stage in OpenFailure::ALL {
        let p = FileValidatorPolicy {
            open: FileOpenPolicy::Deny(stage),
            ..policy(4096, &[Eof])
        };
        compare(plan, p, &fixture.observe(p).unwrap(), 3);
    }
    for threshold in [8, 9] {
        for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
            let p = FileValidatorPolicy {
                allow_mmap_at_most: threshold,
                close,
                ..policy(4096, &[Eof])
            };
            let expected = if threshold == 9 && close == FileClosePolicy::Error {
                7
            } else {
                5
            };
            compare(plan, p, &fixture.observe(p).unwrap(), expected);
        }
    }
    let bytes = vec![b'x'; 4096];
    let full = [Data(&bytes), Eof];
    let p = policy(4096, &full);
    compare(plan, p, &fixture.observe(p).unwrap(), 0);
    let mut short: Vec<_> = bytes.chunks(1).map(Data).collect();
    short.push(Eof);
    let p = policy(4096, &short);
    compare(plan, p, &fixture.observe(p).unwrap(), 0);
    let oversize = [Data(&bytes), Data(b"x")];
    let p = policy(4096, &oversize);
    compare(plan, p, &fixture.observe(p).unwrap(), 4);
    // Fail-closed required read/probe exhaustion and malformed counts on
    // this same max-bound image, not just another small-cap test binary.
    let too_large = vec![b'x'; 4097];
    for schedule in [
        &[][..],
        &[Data(b"x")][..],
        &[Data(&bytes)][..],
        &[Data(b"")][..],
        &[Data(&too_large)][..],
        &[Data(&bytes), Data(b"xx")][..],
    ] {
        let p = policy(4096, schedule);
        let replies = reference_reads(schedule);
        assert_eq!(
            run_checked_file_validator(plan, reference_schedule(p, &replies), 100_000)
                .unwrap()
                .returned(),
            None
        );
        assert!(fixture.observe(p).is_err());
    }
}

#[test]
fn private_closed_file_validator_incomplete_and_malformed_schedules_never_observe_success() {
    use FileValidatorRead::Data;
    let plan = source_plan(4);
    let proof = verify_file_validator(&plan).unwrap();
    let fixture = prepare_fixture(&proof).unwrap();
    for reads in [
        &[][..],
        &[Data(b"a")][..],
        &[Data(b"abcd")][..],
        &[Data(b"")][..],
        &[Data(b"abcde")][..],
        &[Data(b"abcd"), Data(b"xy")][..],
    ] {
        let p = policy(4, reads);
        let responses = reference_reads(reads);
        let reference =
            run_checked_file_validator(&plan, reference_schedule(p, &responses), 100_000).unwrap();
        assert_eq!(reference.returned(), None);
        assert!(fixture.observe(p).is_err());
    }
    assert!(fixture.observe(policy(0, &[])).is_err()); // exact bound tied to source proof
}
