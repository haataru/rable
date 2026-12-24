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
