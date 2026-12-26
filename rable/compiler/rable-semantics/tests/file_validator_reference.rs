use rable_mir::file_validator::{FileValidatorError, FileValidatorPlan};
use rable_semantics::file_validator_reference::{
    CloseResponse, CloseStatus, Completion, Fault, Incomplete, LiveResources, OpenOutcome,
    OpenResponse, Primary, ReadResponse, Region, Rejected, ReleaseOutcome, ReserveOutcome,
    Schedule, run_checked_file_validator,
};

fn schedule<'a>(reads: &'a [ReadResponse<'a>]) -> Schedule<'a> {
    Schedule {
        path_reserve: ReserveOutcome::Available,
        open: OpenResponse::Opened,
        main_reserve: ReserveOutcome::Available,
        probe_reserve: ReserveOutcome::Available,
        reads,
        close: CloseResponse::Closed,
        release: ReleaseOutcome::Released,
    }
}
fn plan(path: &[u8], n: u64) -> FileValidatorPlan {
    FileValidatorPlan::canonical(path, n).unwrap()
}
fn run<'a>(
    p: &'a FileValidatorPlan,
    s: Schedule<'a>,
) -> rable_semantics::file_validator_reference::Report {
    run_checked_file_validator(p, s, 100_000).unwrap()
}
fn all_closed(r: &rable_semantics::file_validator_reference::Report) {
    assert_eq!(
        r.live_resources,
        LiveResources {
            path: false,
            main: false,
            probe: false,
            files: 0
        }
    );
}

#[test]
fn positive_probe_is_required_even_for_zero_byte_bound_and_close_overrides_primary() {
    let p = plan(b"a", 0);
    for (response, primary) in [
        (ReadResponse::Eof, Primary::ValidUtf8),
        (ReadResponse::Error, Primary::ReadError),
        (ReadResponse::Data(&[255]), Primary::TooLong),
    ] {
        for close in [CloseResponse::Closed, CloseResponse::Error] {
            let reads = [response, ReadResponse::Data(&[99])]; // extra response must remain unused
            let report = run(
                &p,
                Schedule {
                    main_reserve: ReserveOutcome::Denied,
                    close,
                    ..schedule(&reads)
                },
            );
            assert_eq!(
                report.returned(),
                Some(if close == CloseResponse::Error {
                    7
                } else {
                    primary.code()
                })
            );
            assert_eq!(report.primary, Some(primary));
            assert_eq!(report.main_reserved, Some(true)); // zero cap needs no host allocation
            assert_eq!(report.probe_reserved, Some(true));
            assert_eq!(
                report.close,
                Some(if close == CloseResponse::Error {
                    CloseStatus::Error
                } else {
                    CloseStatus::Closed
                })
            );
            assert_eq!(report.reads.len(), 1);
            assert_eq!(report.reads[0].region, Region::Probe);
            assert_eq!(report.reads[0].requested, 1);
            assert!(report.main_prefix.as_ref().unwrap().bytes.is_empty());
            assert_eq!(report.main_prefix.as_ref().unwrap().capacity, 0);
            let probe = &report.probe_prefix.as_ref().unwrap().bytes;
            assert_eq!(
                probe,
                if primary == Primary::TooLong {
                    &[255][..]
                } else {
                    &[][..]
                }
            );
            all_closed(&report);
        }
    }
}

#[test]
fn allocation_denial_and_strict_path_errors_never_invent_file_operations() {
    for path in [
        &[][..],
        &[0][..],
        &[b'a', 0, b'b'][..],
        &[0xff][..],
        &[0xed, 0xa0, 0x80][..],
    ] {
        let p = plan(path, 3);
        let report = run(
            &p,
            Schedule {
                open: OpenResponse::Unknown,
                ..schedule(&[])
            },
        );
        assert_eq!(report.returned(), Some(6));
        assert_eq!(report.primary, Some(Primary::InvalidPath));
        assert_eq!(report.path_valid, Some(false));
        assert_eq!(report.path_prefix.as_ref().unwrap().bytes, path);
        assert!(report.open.is_none() && report.reads.is_empty() && report.close.is_none());
        assert_eq!(report.main_reserved, None);
        all_closed(&report);
    }
    let p = plan(b"a", 3);
    let denied = run(
        &p,
        Schedule {
            path_reserve: ReserveOutcome::Denied,
            open: OpenResponse::Unknown,
            ..schedule(&[])
        },
    );
    assert_eq!(denied.returned(), Some(5));
    assert_eq!(denied.primary, Some(Primary::AllocationDenied));
    assert_eq!(denied.path_reserved, Some(false));
    assert_eq!(denied.path_valid, None);
    assert!(denied.open.is_none() && denied.close.is_none());
    all_closed(&denied);
    let denied = run(
        &p,
        Schedule {
            open: OpenResponse::Denied,
            ..schedule(&[])
        },
    );
    assert_eq!(denied.returned(), Some(3));
    assert_eq!(denied.open.unwrap().outcome, OpenOutcome::Denied);
    assert!(denied.reads.is_empty() && denied.close.is_none());
}

#[test]
fn reserve_denial_after_open_closes_once_and_preserves_distinct_created_owners() {
    let p = plan(b"test", 4);
    for (main, probe) in [
        (ReserveOutcome::Denied, ReserveOutcome::Unknown),
        (ReserveOutcome::Available, ReserveOutcome::Denied),
    ] {
        for close in [CloseResponse::Closed, CloseResponse::Error] {
            let report = run(
                &p,
                Schedule {
                    main_reserve: main,
                    probe_reserve: probe,
                    close,
                    ..schedule(&[])
                },
            );
            assert_eq!(report.primary, Some(Primary::AllocationDenied));
            assert_eq!(
                report.returned(),
                Some(if close == CloseResponse::Error { 7 } else { 5 })
            );
            assert_eq!(report.open.as_ref().unwrap().outcome, OpenOutcome::Opened);
            assert!(report.reads.is_empty());
            assert!(report.close.is_some());
            assert!(report.main_prefix.as_ref().unwrap().bytes.is_empty());
            if main == ReserveOutcome::Denied {
                assert!(report.probe_prefix.is_none());
                assert_eq!(report.probe_reserved, None);
            } else {
                assert_eq!(report.probe_reserved, Some(false));
                assert!(report.probe_prefix.as_ref().unwrap().bytes.is_empty());
                assert_ne!(
                    report.main_prefix.as_ref().unwrap().allocation,
                    report.probe_prefix.as_ref().unwrap().allocation
                );
            }
            all_closed(&report);
        }
    }
}

#[test]
fn split_multibyte_scalars_are_classified_only_on_observed_eof() {
    let p = plan("é".as_bytes(), 4);
    for (chunks, terminal, expected) in [
        (
            vec![&[0xf4, 0x8f][..], &[0xbf, 0xbf][..]],
            ReadResponse::Eof,
            Primary::ValidUtf8,
        ),
        (
            vec![&[0xf4, 0x90][..], &[0x80, 0x80][..]],
            ReadResponse::Eof,
            Primary::InvalidUtf8,
        ),
        (vec![&[0xc2][..]], ReadResponse::Eof, Primary::InvalidUtf8),
        (
            vec![&[0xc2][..], &[0x80][..]],
            ReadResponse::Eof,
            Primary::ValidUtf8,
        ),
        (
            vec![&[0xff; 4][..]],
            ReadResponse::Data(&[1]),
            Primary::TooLong,
        ),
        (
            vec![&[0xff; 4][..]],
            ReadResponse::Error,
            Primary::ReadError,
        ),
        (vec![&[0xff][..]], ReadResponse::Error, Primary::ReadError),
    ] {
        let bytes: Vec<_> = chunks.iter().flat_map(|c| c.iter().copied()).collect();
        let mut reads: Vec<_> = chunks.iter().map(|&c| ReadResponse::Data(c)).collect();
        reads.push(terminal);
        reads.push(ReadResponse::Data(&[0])); // no extra read after terminal
        let r = run(&p, schedule(&reads));
        assert_eq!(r.primary, Some(expected), "{chunks:?}");
        assert_eq!(r.returned(), Some(expected.code()));
        assert_eq!(r.reads.len(), chunks.len() + 1);
        assert_eq!(r.main_prefix.as_ref().unwrap().bytes, bytes);
        let terminal = r.reads.last().unwrap();
        assert_eq!(
            terminal.region,
            if bytes.len() == 4 {
                Region::Probe
            } else {
                Region::Main
            }
        );
        assert_eq!(
            terminal.requested,
            if bytes.len() == 4 {
                1
            } else {
                4 - bytes.len() as u64
            }
        );
        assert_eq!(r.path_prefix.as_ref().unwrap().bytes, "é".as_bytes());
        all_closed(&r);
    }
}

#[test]
fn generated_small_schedules_match_independent_length_and_utf8_oracle() {
    // All lengths, uniform chunk partitions and terminal outcomes; compare
    // to the direct specification rather than the concrete FileFrame.
    for n in 0..=5 {
        let p = plan(b"x", n);
        for len in 0..=n {
            for width in 1..=4 {
                for seed in [0u8, 0x61, 0x80, 0xc0] {
                    let bytes: Vec<_> = (0..len).map(|i| seed.wrapping_add(i as u8)).collect();
                    let mut reads: Vec<_> = bytes.chunks(width).map(ReadResponse::Data).collect();
                    for terminal in [ReadResponse::Eof, ReadResponse::Error] {
                        reads.push(terminal);
                        let expected = match terminal {
                            ReadResponse::Error => Primary::ReadError,
                            _ if std::str::from_utf8(&bytes).is_ok() => Primary::ValidUtf8,
                            _ => Primary::InvalidUtf8,
                        };
                        let r = run(&p, schedule(&reads));
                        assert_eq!(r.primary, Some(expected));
                        assert_eq!(r.main_prefix.as_ref().unwrap().bytes, bytes);
                        let mut total = 0;
                        for row in &r.reads {
                            if row.region == Region::Main {
                                assert_eq!(row.requested, n - total);
                                total += row.actual;
                            } else {
                                assert_eq!(total, n);
                                assert_eq!(row.requested, 1);
                            }
                        }
                        assert_eq!(total, len);
                        assert_eq!(r.reads.len(), reads.len());
                        all_closed(&r);
                        reads.pop();
                    }
                }
            }
        }
    }
}

#[test]
fn maximum_one_byte_progress_and_whole_chunk_have_same_primary_and_full_prefix() {
    let p = plan(b"a", 4096);
    let bytes = vec![b'x'; 4096];
    let mut reads: Vec<_> = bytes.chunks(1).map(ReadResponse::Data).collect();
    reads.push(ReadResponse::Eof);
    let r = run(&p, schedule(&reads));
    assert_eq!(r.returned(), Some(0));
    assert_eq!(r.main_prefix.as_ref().unwrap().bytes, bytes);
    assert_eq!(r.reads.len(), 4097);
    for (offset, row) in r.reads[..4096].iter().enumerate() {
        assert_eq!(row.requested, 4096 - offset as u64);
        assert_eq!(row.actual, 1);
    }
    assert_eq!(r.reads[4096].region, Region::Probe);
    all_closed(&r);
    let r = run(
        &p,
        schedule(&[ReadResponse::Data(&bytes), ReadResponse::Eof]),
    );
    assert_eq!(r.returned(), Some(0));
    assert_eq!(r.reads.len(), 2);
    assert_eq!(r.main_prefix.as_ref().unwrap().bytes, bytes);
    all_closed(&r);
}

#[test]
fn missing_or_malformed_schedule_and_fuel_are_not_normal_returns() {
    let p = plan(b"a", 2);
    let report = run(&p, schedule(&[ReadResponse::Data(b"ab")]));
    assert_eq!(
        report.completion,
        Completion::Incomplete(Incomplete::MissingReadResponse)
    );
    assert_eq!(report.reads.len(), 1);
    assert_eq!(report.main_prefix.as_ref().unwrap().bytes, b"ab");
    assert_eq!(report.returned(), None);
    assert_eq!(report.live_resources.files, 1);
    for bad in [ReadResponse::Data(&[]), ReadResponse::Data(b"abc")] {
        let report = run(&p, schedule(&[bad]));
        assert!(matches!(
            report.completion,
            Completion::Fault(Fault::MalformedData { .. })
        ));
        assert!(report.reads.is_empty());
        assert!(report.main_prefix.as_ref().unwrap().bytes.is_empty());
        assert_eq!(report.primary, None);
    }
    let report = run(
        &p,
        Schedule {
            close: CloseResponse::Unknown,
            ..schedule(&[ReadResponse::Eof])
        },
    );
    assert!(matches!(report.completion, Completion::Incomplete(_)));
    assert_eq!(report.primary, Some(Primary::ValidUtf8));
    assert_eq!(report.close, None);
    assert_eq!(report.live_resources.files, 1);
    let report = run_checked_file_validator(&p, schedule(&[ReadResponse::Eof]), 1).unwrap();
    assert_eq!(report.completion, Completion::Incomplete(Incomplete::Fuel));
    assert_eq!(report.returned(), None);
}

#[test]
fn mutated_typed_plan_is_rejected_before_any_schedule_is_used() {
    let p = plan(b"a", 2);
    let mut bad = p.clone();
    bad.path[0] = b'b';
    assert_eq!(
        run_checked_file_validator(&bad, schedule(&[]), 100),
        Err(Rejected::TypedPlan(FileValidatorError::Graph))
    );
    let mut bad = p.clone();
    bad.invariants.pop();
    assert_eq!(
        run_checked_file_validator(&bad, schedule(&[]), 100),
        Err(Rejected::TypedPlan(FileValidatorError::Invariants))
    );
    let mut bad = p;
    bad.blocks[16].ops.clear();
    assert_eq!(
        run_checked_file_validator(&bad, schedule(&[]), 100),
        Err(Rejected::TypedPlan(FileValidatorError::Graph))
    );
}

// These are fixed application observations, not generated from the
// FileFrame interpreter or the platform UTF-8 implementation.
#[test]
fn literal_complete_read_transcripts_and_close_precedence() {
    use rable_semantics::file_validator_reference::{Point, ReadObservation};

    fn row(region: Region, requested: u64, status: u8, bytes: &[u8]) -> ReadObservation {
        ReadObservation {
            region,
            requested,
            actual: bytes.len() as u64,
            status,
            bytes: bytes.to_vec(),
        }
    }

    struct Case {
        name: &'static str,
        primary: Primary,
        code: u8,
        replies: Vec<ReadResponse<'static>>,
        rows: Vec<ReadObservation>,
        main: &'static [u8],
        probe: &'static [u8],
        classifies: bool,
    }

    use Region::{Main, Probe};
    let cases = [
        Case {
            name: "four-byte scalar fragmented into three chunks, exact cap",
            primary: Primary::ValidUtf8,
            code: 0,
            replies: vec![
                ReadResponse::Data(b"\xf0"),
                ReadResponse::Data(b"\x9f\x98"),
                ReadResponse::Data(b"\x80"),
                ReadResponse::Eof,
            ],
            rows: vec![
                row(Main, 4, 0, b"\xf0"),
                row(Main, 3, 0, b"\x9f\x98"),
                row(Main, 1, 0, b"\x80"),
                row(Probe, 1, 1, b""),
            ],
            main: b"\xf0\x9f\x98\x80",
            probe: b"",
            classifies: true,
        },
        Case {
            name: "NUL valid in contents, early EOF",
            primary: Primary::ValidUtf8,
            code: 0,
            replies: vec![
                ReadResponse::Data(b"a\0"),
                ReadResponse::Data(b"b"),
                ReadResponse::Eof,
            ],
            rows: vec![
                row(Main, 4, 0, b"a\0"),
                row(Main, 2, 0, b"b"),
                row(Main, 1, 1, b""),
            ],
            main: b"a\0b",
            probe: b"",
            classifies: true,
        },
        Case {
            name: "surrogate scalar across chunks, early EOF",
            primary: Primary::InvalidUtf8,
            code: 1,
            replies: vec![
                ReadResponse::Data(b"\xed"),
                ReadResponse::Data(b"\xa0\x80"),
                ReadResponse::Eof,
            ],
            rows: vec![
                row(Main, 4, 0, b"\xed"),
                row(Main, 3, 0, b"\xa0\x80"),
                row(Main, 1, 1, b""),
            ],
            main: b"\xed\xa0\x80",
            probe: b"",
            classifies: true,
        },
        Case {
            name: "truncated scalar at exact cap",
            primary: Primary::InvalidUtf8,
            code: 1,
            replies: vec![ReadResponse::Data(b"ab\xe2\x82"), ReadResponse::Eof],
            rows: vec![row(Main, 4, 0, b"ab\xe2\x82"), row(Probe, 1, 1, b"")],
            main: b"ab\xe2\x82",
            probe: b"",
            classifies: true,
        },
        Case {
            name: "read error after malformed prefix, no UTF-8 classification",
            primary: Primary::ReadError,
            code: 2,
            replies: vec![ReadResponse::Data(b"\xff"), ReadResponse::Error],
            rows: vec![row(Main, 4, 0, b"\xff"), row(Main, 3, 2, b"")],
            main: b"\xff",
            probe: b"",
            classifies: false,
        },
        Case {
            name: "positive probe completes a scalar beyond cap, still oversize",
            primary: Primary::TooLong,
            code: 4,
            replies: vec![
                ReadResponse::Data(b"ab\xe2\x82"),
                ReadResponse::Data(b"\xac"),
            ],
            rows: vec![row(Main, 4, 0, b"ab\xe2\x82"), row(Probe, 1, 0, b"\xac")],
            main: b"ab\xe2\x82",
            probe: b"\xac",
            classifies: false,
        },
        Case {
            name: "probe error after exactly full valid prefix",
            primary: Primary::ReadError,
            code: 2,
            replies: vec![ReadResponse::Data(b"abcd"), ReadResponse::Error],
            rows: vec![row(Main, 4, 0, b"abcd"), row(Probe, 1, 2, b"")],
            main: b"abcd",
            probe: b"",
            classifies: false,
        },
    ];

    let p = plan(b"x", 4);
    for mut case in cases {
        // If a terminal is accidentally interpreted as progress, the
        // unsupported next response must not be hidden by a normal return.
        case.replies.push(ReadResponse::Unknown);
        for close in [CloseResponse::Closed, CloseResponse::Error] {
            let r = run(
                &p,
                Schedule {
                    close,
                    ..schedule(&case.replies)
                },
            );
            assert_eq!(r.primary, Some(case.primary), "{}", case.name);
            let (code, close_status) = if close == CloseResponse::Error {
                (7, CloseStatus::Error)
            } else {
                (case.code, CloseStatus::Closed)
            };
            assert_eq!(r.completion, Completion::Returned(code), "{}", case.name);
            assert_eq!(r.close, Some(close_status), "{}", case.name);
            assert_eq!(r.reads, case.rows, "{}", case.name);
            let main = r.main_prefix.as_ref().unwrap();
            let probe = r.probe_prefix.as_ref().unwrap();
            assert_eq!((main.capacity, main.bytes.as_slice()), (4, case.main));
            assert_eq!((probe.capacity, probe.bytes.as_slice()), (1, case.probe));
            let path = r.path_prefix.as_ref().unwrap();
            assert_eq!((path.capacity, path.bytes.as_slice()), (1, b"x".as_slice()));
            assert_ne!(main.allocation, probe.allocation);
            assert_ne!(path.allocation, main.allocation);
            assert_ne!(path.allocation, probe.allocation);
            assert_eq!(
                r.checkpoints
                    .iter()
                    .filter(|x| x.point == Point::Classification)
                    .count(),
                usize::from(case.classifies),
                "{}",
                case.name,
            );
            let last = r.checkpoints.last().unwrap();
            assert_eq!(last.point, Point::Cleanup);
            assert_eq!(last.total, case.main.len() as u64);
            assert_eq!(
                last.main_requests,
                case.rows.iter().filter(|x| x.region == Main).count() as u64
            );
            assert_eq!(
                last.probe_requests,
                case.rows.iter().filter(|x| x.region == Probe).count() as u64
            );
            all_closed(&r);
        }
    }
}

#[test]
fn unfinished_probe_and_cleanup_never_claim_a_normal_return() {
    use rable_semantics::{byte_vec, file_reference};

    let p = plan(b"x", 2);
    // Exact cap has been filled. An invalid, absent, or unknown probe
    // must not be conflated with an ordinary EOF or read error.
    let prefix = ReadResponse::Data(b"ab");
    for (tail, expected) in [
        (
            None,
            Completion::Incomplete(Incomplete::MissingReadResponse),
        ),
        (
            Some(ReadResponse::Unknown),
            Completion::Incomplete(Incomplete::File(file_reference::Inconclusive::ReadResponse)),
        ),
        (
            Some(ReadResponse::Data(b"")),
            Completion::Fault(Fault::MalformedData {
                requested: 1,
                actual: 0,
            }),
        ),
        (
            Some(ReadResponse::Data(b"cd")),
            Completion::Fault(Fault::MalformedData {
                requested: 1,
                actual: 2,
            }),
        ),
    ] {
        let mut reads = vec![prefix];
        reads.extend(tail);
        let r = run(&p, schedule(&reads));
        assert_eq!(r.completion, expected);
        assert_eq!(r.returned(), None);
        assert_eq!(r.primary, None);
        assert_eq!(r.close, None);
        assert_eq!(r.reads.len(), 1);
        assert_eq!(r.main_prefix.as_ref().unwrap().bytes, b"ab");
        assert!(r.probe_prefix.as_ref().unwrap().bytes.is_empty());
        assert_eq!(
            r.live_resources,
            LiveResources {
                path: false,
                main: true,
                probe: true,
                files: 1
            }
        );
    }

    // Ordinary close error retires the logical file; an unknown close
    // response does not. No success is manufactured from a known primary.
    let r = run(
        &p,
        Schedule {
            close: CloseResponse::Unknown,
            ..schedule(&[prefix, ReadResponse::Eof])
        },
    );
    assert_eq!(
        r.completion,
        Completion::Incomplete(Incomplete::File(
            file_reference::Inconclusive::CloseResponse
        ))
    );
    assert_eq!(r.primary, Some(Primary::ValidUtf8));
    assert_eq!(r.close, None);
    assert_eq!(
        r.live_resources,
        LiveResources {
            path: false,
            main: true,
            probe: true,
            files: 1
        }
    );
    assert_eq!(r.returned(), None);

    // In this reference schedule the same release response is supplied
    // to each drop. The first positive owner is the path, already opened
    // but not dropped when release is failed/unknown.
    for (release, expected) in [
        (
            ReleaseOutcome::Failed,
            Completion::Fault(Fault::Buffer(byte_vec::Fault::MappingReleaseFailed)),
        ),
        (
            ReleaseOutcome::Unknown,
            Completion::Incomplete(Incomplete::Buffer(byte_vec::Inconclusive::Release)),
        ),
    ] {
        let r = run(
            &p,
            Schedule {
                release,
                ..schedule(&[ReadResponse::Unknown])
            },
        );
        assert_eq!(r.completion, expected);
        assert_eq!(r.open.as_ref().unwrap().outcome, OpenOutcome::Opened);
        assert_eq!(r.path_prefix.as_ref().unwrap().bytes, b"x");
        assert!(r.main_prefix.is_none() && r.probe_prefix.is_none());
        assert_eq!(r.primary, None);
        assert_eq!(r.close, None);
        assert!(r.reads.is_empty());
        assert_eq!(r.returned(), None);
        assert_eq!(
            r.live_resources,
            LiveResources {
                path: true,
                main: false,
                probe: false,
                files: 1
            }
        );
    }
}

#[test]
fn literal_early_denials_do_not_consume_later_responses() {
    // All unread later responses are intentionally unknown or erroneous.
    // Open denial must not be changed into close error, and invalid path
    // must not be changed into open denial.
    for (path, path_reserve, open, validity, primary, code) in [
        (
            b"x".as_slice(),
            ReserveOutcome::Denied,
            OpenResponse::Unknown,
            None,
            Primary::AllocationDenied,
            5,
        ),
        (
            b"x\0".as_slice(),
            ReserveOutcome::Available,
            OpenResponse::Denied,
            Some(false),
            Primary::InvalidPath,
            6,
        ),
        (
            b"x".as_slice(),
            ReserveOutcome::Available,
            OpenResponse::Denied,
            Some(true),
            Primary::OpenDenied,
            3,
        ),
    ] {
        let p = plan(path, 4);
        let r = run(
            &p,
            Schedule {
                path_reserve,
                open,
                main_reserve: ReserveOutcome::Unknown,
                probe_reserve: ReserveOutcome::Unknown,
                close: CloseResponse::Error,
                ..schedule(&[ReadResponse::Unknown])
            },
        );
        assert_eq!(r.completion, Completion::Returned(code));
        assert_eq!(r.path_valid, validity);
        assert_eq!(r.primary, Some(primary));
        assert_eq!(
            r.open.as_ref().map(|o| (o.path.as_slice(), o.outcome)),
            (primary == Primary::OpenDenied).then_some((path, OpenOutcome::Denied))
        );
        assert_eq!(r.main_reserved, None);
        assert_eq!(r.probe_reserved, None);
        assert!(r.main_prefix.is_none() && r.probe_prefix.is_none());
        assert_eq!(r.close, None);
        assert!(r.reads.is_empty() && r.checkpoints.is_empty());
        all_closed(&r);
    }
}
