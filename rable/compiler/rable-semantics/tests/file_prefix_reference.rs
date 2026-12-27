use rable_mir::file_prefix::{FilePrefixError, FilePrefixExit, FilePrefixOp, FilePrefixPlan};
use rable_semantics::file_prefix_reference::*;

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
fn run(n: u64, s: Schedule<'_>) -> Report {
    run_checked_file_prefix(&FilePrefixPlan::canonical(n).unwrap(), s, 10_000).unwrap()
}
fn closed(report: &Report) {
    assert_eq!(
        report.live_resources,
        LiveResources {
            path: false,
            main: false,
            probe: false,
            files: 0
        }
    );
}
fn row(region: Region, requested: u64, status: u8, bytes: &[u8]) -> ReadObservation {
    ReadObservation {
        region,
        requested,
        actual: bytes.len() as u64,
        status,
        bytes: bytes.to_vec(),
    }
}

#[test]
fn exact_staged_graph_returns_actual_copy_after_eof_close_and_drops() {
    use ReadResponse::{Data, Eof};
    let plan = FilePrefixPlan::canonical(16).unwrap();
    let reads = [
        Data(&[0x10, 0x11, 0x12]),
        Data(&[0x13, 0x14, 0x15, 0x16, 0x17]),
        Data(&[0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f]),
        Eof,
        Data(b"unused"),
    ];
    let report = run_checked_file_prefix(&plan, schedule(&reads), 10_000).unwrap();
    assert_eq!(
        report.completion,
        Completion::Ready(CopyPrefix {
            lo: 0x1716151413121110,
            hi: 0x1f1e1d1c1b1a1918,
            used: 16
        })
    );
    assert_eq!(
        report.reads,
        [
            row(Region::Main, 16, 0, &[0x10, 0x11, 0x12]),
            row(Region::Main, 13, 0, &[0x13, 0x14, 0x15, 0x16, 0x17]),
            row(
                Region::Main,
                8,
                0,
                &[0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f]
            ),
            row(Region::Probe, 1, 1, b"")
        ]
    );
    assert_eq!((report.reads_consumed, report.unused_reads), (4, 1));
    assert_eq!(report.path_prefix.as_ref().unwrap().bytes, b"input.txt");
    assert_eq!(
        report.main_prefix.as_ref().unwrap().bytes,
        (0x10u8..=0x1f).collect::<Vec<_>>()
    );
    assert!(report.probe_prefix.as_ref().unwrap().bytes.is_empty());
    assert_ne!(
        report.main_prefix.as_ref().unwrap().allocation,
        report.probe_prefix.as_ref().unwrap().allocation
    );
    assert!(report.copied_before_cleanup);
    assert_eq!(report.close, Some(CloseStatus::Closed));
    assert!(report.blocks.ends_with(&[
        plan.cutpoints.snapshot,
        plan.cutpoints.acquisition.cleanup,
        plan.cutpoints.post_close,
        plan.cutpoints.ready
    ]));
    closed(&report);

    // Raw byte payload, including malformed UTF-8 and NUL, is data rather
    // than a UTF-8 application result in this new staged driver.
    let report = run(16, schedule(&[Data(&[0xff, 0x80]), Data(&[0, 0x41]), Eof]));
    assert_eq!(
        report.completion,
        Completion::Ready(CopyPrefix {
            lo: 0x410080ff,
            hi: 0,
            used: 4
        })
    );
    assert_eq!(
        report.reads,
        [
            row(Region::Main, 16, 0, &[0xff, 0x80]),
            row(Region::Main, 14, 0, &[0, 0x41]),
            row(Region::Main, 12, 1, b"")
        ]
    );
    closed(&report);
}

#[test]
fn zero_bound_and_positive_probe_transport_errors_never_expose_copy() {
    use ReadResponse::{Data, Eof, Error};
    let zero = FilePrefixPlan::canonical(0).unwrap();
    for (reply, expected, copied) in [
        (
            Eof,
            Completion::Ready(CopyPrefix {
                lo: 0,
                hi: 0,
                used: 0,
            }),
            true,
        ),
        (Data(b"x"), Completion::Failed(4), false),
        (Error, Completion::Failed(2), false),
    ] {
        let reads = [reply, Eof];
        for close in [CloseResponse::Closed, CloseResponse::Error] {
            let report = run_checked_file_prefix(
                &zero,
                Schedule {
                    close,
                    ..schedule(&reads)
                },
                10_000,
            )
            .unwrap();
            assert_eq!(
                report.completion,
                if close == CloseResponse::Error {
                    Completion::Failed(7)
                } else {
                    expected
                }
            );
            assert_eq!(report.copied_before_cleanup, copied);
            assert_eq!(report.reads.len(), 1);
            assert_eq!(report.reads[0].region, Region::Probe);
            assert_eq!(report.reads[0].requested, 1);
            assert!(report.main_prefix.as_ref().unwrap().bytes.is_empty());
            assert_eq!(report.unused_reads, 1);
            if close == CloseResponse::Error {
                assert!(!report.blocks.contains(&zero.cutpoints.ready));
            }
            closed(&report);
        }
    }
    for (reads, code) in [
        (&[Data(b"ab"), Error][..], 2),
        (&[Data(b"abcd"), Data(b"x")][..], 4),
        (&[Data(b"abcd"), Error][..], 2),
    ] {
        for close in [CloseResponse::Closed, CloseResponse::Error] {
            let r = run(
                4,
                Schedule {
                    close,
                    ..schedule(reads)
                },
            );
            assert_eq!(
                r.completion,
                Completion::Failed(if close == CloseResponse::Error {
                    7
                } else {
                    code
                })
            );
            assert!(!r.copied_before_cleanup);
            closed(&r);
        }
    }
}

#[test]
fn early_denials_and_close_errors_consume_only_created_resources() {
    use ReadResponse::Eof;
    let reads = [Eof];
    let base = schedule(&reads);
    let report = run(
        4,
        Schedule {
            path_reserve: ReserveOutcome::Denied,
            open: OpenResponse::Unknown,
            close: CloseResponse::Unknown,
            ..base
        },
    );
    assert_eq!(report.completion, Completion::Failed(5));
    assert!(report.open.is_none() && report.close.is_none());
    assert_eq!(report.unused_reads, 1);
    closed(&report);
    let report = run(
        4,
        Schedule {
            open: OpenResponse::Denied,
            main_reserve: ReserveOutcome::Unknown,
            close: CloseResponse::Unknown,
            ..base
        },
    );
    assert_eq!(report.completion, Completion::Failed(3));
    assert_eq!(report.open.as_ref().unwrap().outcome, OpenOutcome::Denied);
    assert!(report.close.is_none());
    assert!(report.main_prefix.is_none());
    assert_eq!(report.unused_reads, 1);
    closed(&report);
    for (main, probe, expect_probe) in [
        (ReserveOutcome::Denied, ReserveOutcome::Unknown, false),
        (ReserveOutcome::Available, ReserveOutcome::Denied, true),
    ] {
        for close in [CloseResponse::Closed, CloseResponse::Error] {
            let report = run(
                4,
                Schedule {
                    main_reserve: main,
                    probe_reserve: probe,
                    close,
                    ..base
                },
            );
            assert_eq!(
                report.completion,
                Completion::Failed(if close == CloseResponse::Error { 7 } else { 5 })
            );
            assert_eq!(report.probe_prefix.is_some(), expect_probe);
            assert!(report.main_prefix.as_ref().unwrap().bytes.is_empty());
            assert!(!report.copied_before_cleanup);
            assert_eq!(report.reads_consumed, 0);
            closed(&report);
        }
    }
}

#[test]
fn unknown_malformed_or_unfinished_acquisition_never_returns_ready_or_failure_code() {
    use ReadResponse::{Data, Eof, Unknown};
    let base = schedule(&[Eof]);
    for s in [
        Schedule {
            path_reserve: ReserveOutcome::Unknown,
            ..base
        },
        Schedule {
            open: OpenResponse::Unknown,
            ..base
        },
        Schedule {
            main_reserve: ReserveOutcome::Unknown,
            ..base
        },
        Schedule {
            probe_reserve: ReserveOutcome::Unknown,
            ..base
        },
        Schedule { reads: &[], ..base },
        Schedule {
            reads: &[Unknown],
            ..base
        },
        Schedule {
            reads: &[Data(b"a")],
            ..base
        },
        Schedule {
            reads: &[Data(b"abcd")],
            ..base
        },
        Schedule {
            close: CloseResponse::Unknown,
            ..base
        },
        Schedule {
            release: ReleaseOutcome::Unknown,
            ..base
        },
    ] {
        let report = run(4, s);
        assert!(
            matches!(report.completion, Completion::Incomplete(_)),
            "{report:?}"
        );
    }
    for reads in [
        &[Data(b"")][..],
        &[Data(b"abcde")][..],
        &[Data(b"abcd"), Data(b"xy")][..],
    ] {
        let report = run(4, schedule(reads));
        assert!(matches!(
            report.completion,
            Completion::Fault(Fault::MalformedData { .. })
        ));
    }
    let report = run(
        4,
        Schedule {
            release: ReleaseOutcome::Failed,
            ..base
        },
    );
    assert!(matches!(report.completion, Completion::Fault(_)));
    let report = run_checked_file_prefix(&FilePrefixPlan::canonical(4).unwrap(), base, 1).unwrap();
    assert_eq!(report.completion, Completion::Incomplete(Incomplete::Fuel));
    // On real EOF, an unknown close is not a successful Ready value, even
    // though the staged snapshot was correctly copied before cleanup.
    let report = run(
        4,
        Schedule {
            close: CloseResponse::Unknown,
            ..base
        },
    );
    assert!(report.copied_before_cleanup && report.live_resources.files == 1);
    assert!(matches!(report.completion, Completion::Incomplete(_)));
}

#[test]
fn actual_mutated_graph_is_rejected_before_schedule_is_consumed() {
    let plan = FilePrefixPlan::canonical(4).unwrap();
    let s = schedule(&[ReadResponse::Unknown]);
    let mut bad = plan.clone();
    bad.path[0] = b'x';
    assert_eq!(
        run_checked_file_prefix(&bad, s, 0),
        Err(Rejected::TypedPlan(FilePrefixError::Path))
    );
    let mut bad = plan.clone();
    bad.blocks[bad.cutpoints.snapshot].ops[0] = FilePrefixOp::SnapshotPrefix {
        owner: bad.ids.probe,
        lo: bad.copy.lo,
        hi: bad.copy.hi,
        used: bad.copy.used,
    };
    assert_eq!(
        run_checked_file_prefix(&bad, s, 0),
        Err(Rejected::TypedPlan(FilePrefixError::Graph))
    );
    let mut bad = plan.clone();
    bad.blocks[bad.cutpoints.snapshot].exit = FilePrefixExit::Goto(bad.cutpoints.ready);
    assert_eq!(
        run_checked_file_prefix(&bad, s, 0),
        Err(Rejected::TypedPlan(FilePrefixError::Graph))
    );
    let mut bad = plan;
    bad.blocks[bad.cutpoints.ready].exit = FilePrefixExit::Ready {
        lo: bad.copy.hi,
        hi: bad.copy.lo,
        used: bad.copy.used,
    };
    assert_eq!(
        run_checked_file_prefix(&bad, s, 0),
        Err(Rejected::TypedPlan(FilePrefixError::Graph))
    );
}

#[test]
fn every_small_bound_and_partition_agrees_with_independent_byte_lane_oracle() {
    use ReadResponse::{Data, Eof};
    for n in 0..=16u64 {
        let plan = FilePrefixPlan::canonical(n).unwrap();
        for len in 0..=n {
            for width in 1..=3 {
                for seed in [0u8, 0x80] {
                    let bytes: Vec<_> = (0..len as u8).map(|i| seed.wrapping_add(i)).collect();
                    let mut reads: Vec<_> = bytes.chunks(width).map(Data).collect();
                    reads.push(Eof);
                    let r = run_checked_file_prefix(&plan, schedule(&reads), 10_000).unwrap();
                    // Independent lane construction using byte arrays, not the
                    // evaluator's arithmetic shift implementation.
                    let mut padded = [0u8; 16];
                    padded[..bytes.len()].copy_from_slice(&bytes);
                    let want = CopyPrefix {
                        lo: u64::from_le_bytes(padded[..8].try_into().unwrap()),
                        hi: u64::from_le_bytes(padded[8..].try_into().unwrap()),
                        used: len,
                    };
                    assert_eq!(r.completion, Completion::Ready(want));
                    assert_eq!(r.main_prefix.as_ref().unwrap().bytes, bytes);
                    assert_eq!(r.reads_consumed, reads.len());
                    assert!(r.copied_before_cleanup);
                    closed(&r);
                    let last = r.reads.last().unwrap();
                    assert_eq!(last.status, 1);
                    assert_eq!(
                        last.region,
                        if len == n {
                            Region::Probe
                        } else {
                            Region::Main
                        }
                    );
                    let mut total = 0;
                    for row in &r.reads {
                        if row.region == Region::Main {
                            assert_eq!(row.requested, n - total);
                            total += row.actual;
                        } else {
                            assert_eq!(row.requested, 1);
                        }
                    }
                    assert_eq!(total, len);
                }
            }
        }
    }
}
