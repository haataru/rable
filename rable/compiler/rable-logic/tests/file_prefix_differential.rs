//! Differential checks of local transport projection against the actual
//! reachable staged graph interpreter. Not a source or admission token.
use rable_logic::file_prefix_rule::{
    Acquisition, CloseOutcome, FilePrefixRule, PackedPrefix, ReadPhase, Reason, RoleSnapshot,
    Terminal, TransportFailure, bounded_file_prefix, check_rule, finish, pack_snapshot,
};
use rable_mir::file_prefix::FilePrefixPlan;
use rable_semantics::file_prefix_reference::{
    CloseResponse, CloseStatus, Completion, CopyPrefix, LiveResources, OpenOutcome, OpenResponse,
    Prefix, ReadResponse, Region, ReleaseOutcome, Report, ReserveOutcome, Schedule,
    run_checked_file_prefix,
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

/// Determine an actual normal acquisition reason from observations, not the
/// symbolic rule's list or the numeric return code. Structurally listed but
/// infeasible fixed-path branches cannot be fabricated here.
fn observed_reason(report: &Report) -> Option<Reason> {
    if !matches!(
        report.completion,
        Completion::Ready(_) | Completion::Failed(_)
    ) {
        return None;
    }
    assert_eq!(
        report.live_resources,
        LiveResources {
            path: false,
            main: false,
            probe: false,
            files: 0
        }
    );
    Some(if report.path_reserved == Some(false) {
        Reason::PathReserveDenied
    } else if report
        .open
        .as_ref()
        .is_some_and(|o| o.outcome == OpenOutcome::Denied)
    {
        Reason::OpenDenied
    } else if report.main_reserved == Some(false) {
        Reason::MainReserveDenied
    } else if report.probe_reserved == Some(false) {
        Reason::ProbeReserveDenied
    } else {
        let last = report
            .reads
            .last()
            .expect("ordinary completed acquisition has actual terminal read");
        match (last.region, last.status) {
            (Region::Main, 1) => Reason::MainEof,
            (Region::Main, 2) => Reason::MainError,
            (Region::Probe, 0) => Reason::ProbeData,
            (Region::Probe, 1) => Reason::ProbeEof,
            (Region::Probe, 2) => Reason::ProbeError,
            _ => panic!("normal return without permitted terminal response"),
        }
    })
}

fn assert_role(kind: RoleSnapshot, role: Option<&Prefix>, report: &Report) {
    let prefix = match kind {
        RoleSnapshot::Absent => {
            assert!(role.is_none());
            return;
        }
        _ => role.expect("created role requires actual initialized-prefix observation"),
    };
    match kind {
        RoleSnapshot::Absent => unreachable!(),
        RoleSnapshot::Empty => assert!(prefix.bytes.is_empty()),
        RoleSnapshot::LiteralPathPrefix => {
            panic!("checked fixed literal reserve cannot produce failed push")
        }
        RoleSnapshot::LiteralPath => assert_eq!(prefix.bytes, b"input.txt"),
        RoleSnapshot::MainAcknowledgedPrefix => {
            let expected: Vec<_> = report
                .reads
                .iter()
                .filter(|r| r.region == Region::Main)
                .flat_map(|r| r.bytes.iter().copied())
                .collect();
            assert_eq!(prefix.bytes, expected);
        }
        RoleSnapshot::ProbeByte => {
            let observed = report.reads.last().unwrap();
            assert_eq!(
                (observed.region, observed.status, observed.actual),
                (Region::Probe, 0, 1)
            );
            assert_eq!(prefix.bytes, observed.bytes);
        }
    }
}

fn compare(rule: &FilePrefixRule, report: &Report, literal_reason: Reason) {
    let reason = observed_reason(report).expect("ordinary observed lifecycle");
    assert_eq!(reason, literal_reason);
    let edge = rule.exits.iter().find(|e| e.reason == reason).unwrap();
    let actual_roles = [
        report.path_prefix.as_ref(),
        report.main_prefix.as_ref(),
        report.probe_prefix.as_ref(),
    ];
    let created = actual_roles.map(|role| u8::from(role.is_some()));
    assert_eq!(edge.created, created);
    assert_eq!(edge.dropped, created); // actual normal interpreter exit has no live roles
    for (kind, role) in edge.snapshots.iter().copied().zip(actual_roles) {
        assert_role(kind, role, report);
    }
    assert_eq!(edge.open_attempted, report.open.is_some());
    assert_eq!(
        edge.file_opened,
        report
            .open
            .as_ref()
            .is_some_and(|o| o.outcome == OpenOutcome::Opened)
    );
    assert_eq!(edge.close_attempts, u8::from(report.close.is_some()));
    let phase = match report.reads.last() {
        None => ReadPhase::None,
        Some(row) if row.region == Region::Probe => ReadPhase::FullThenProbe,
        Some(_) => ReadPhase::MainTerminal,
    };
    assert_eq!(edge.read_phase, phase);
    assert_eq!(edge.copy_prefix_before_drop, report.copied_before_cleanup);
    let close = report.close.map(|c| match c {
        CloseStatus::Closed => CloseOutcome::Closed,
        CloseStatus::Error => CloseOutcome::Error,
    });
    let terminal = finish(rule, reason, close).unwrap();
    match terminal {
        Terminal::SnapshotReady => {
            assert_eq!(edge.acquisition, Acquisition::CompletePrefix);
            let main = report.main_prefix.as_ref().unwrap();
            let PackedPrefix { lo, hi, used } = pack_snapshot(rule.limit, &main.bytes).unwrap();
            assert_eq!(
                report.completion,
                Completion::Ready(CopyPrefix { lo, hi, used })
            );
            assert_eq!(close, Some(CloseOutcome::Closed));
            assert!(report.copied_before_cleanup);
        }
        Terminal::Failed(failure) => {
            let code = match failure {
                TransportFailure::AllocationDenied => 5,
                TransportFailure::InvalidPath => 6,
                TransportFailure::OpenDenied => 3,
                TransportFailure::ReadError => 2,
                TransportFailure::Oversize => 4,
            };
            assert_eq!(report.completion, Completion::Failed(code));
            assert!(!report.copied_before_cleanup);
        }
        Terminal::CloseError => assert_eq!(report.completion, Completion::Failed(7)),
    }
}

#[test]
fn actual_reachable_terminals_match_independent_local_relation_and_packing() {
    use ReadResponse::{Data, Eof, Error};
    // Every row specifies a literal reachable reason; include all9 reachable
    // lifecycle reasons, not the infeasible fixed-path push/invalid-path rows.
    let rows: &[(u64, &[ReadResponse<'_>], Reason)] = &[
        (0, &[Eof, Eof], Reason::ProbeEof),
        (0, &[Data(b"x"), Eof], Reason::ProbeData),
        (0, &[Error], Reason::ProbeError),
        (1, &[Eof], Reason::MainEof),
        (1, &[Error], Reason::MainError),
        (1, &[Data(&[0xff]), Eof], Reason::ProbeEof),
        (1, &[Data(&[0]), Data(b"x")], Reason::ProbeData),
        (
            16,
            &[Data(b"a\0\xff"), Data(b"b"), Eof, Error],
            Reason::MainEof,
        ),
        (
            16,
            &[Data(b"01234567"), Data(b"89abcdef"), Eof],
            Reason::ProbeEof,
        ),
        (
            16,
            &[Data(b"0123456789abcdef"), Data(b"g")],
            Reason::ProbeData,
        ),
        (16, &[Data(b"0123456789abcdef"), Error], Reason::ProbeError),
        (16, &[Data(&[0xff]), Error], Reason::MainError),
    ];
    for &(n, reads, reason) in rows {
        let plan = FilePrefixPlan::canonical(n).unwrap();
        let rule = bounded_file_prefix(n);
        check_rule(&rule).unwrap();
        for close in [CloseResponse::Closed, CloseResponse::Error] {
            let report = run_checked_file_prefix(
                &plan,
                Schedule {
                    close,
                    ..schedule(reads)
                },
                10_000,
            )
            .unwrap();
            compare(&rule, &report, reason);
        }
    }
    let plan = FilePrefixPlan::canonical(16).unwrap();
    let rule = bounded_file_prefix(16);
    let base = schedule(&[Eof]);
    for (s, reason) in [
        (
            Schedule {
                path_reserve: ReserveOutcome::Denied,
                open: OpenResponse::Unknown,
                close: CloseResponse::Unknown,
                ..base
            },
            Reason::PathReserveDenied,
        ),
        (
            Schedule {
                open: OpenResponse::Denied,
                close: CloseResponse::Unknown,
                ..base
            },
            Reason::OpenDenied,
        ),
    ] {
        let report = run_checked_file_prefix(&plan, s, 10_000).unwrap();
        compare(&rule, &report, reason);
        assert_eq!(report.reads_consumed, 0);
    }
    for (main, probe, reason) in [
        (
            ReserveOutcome::Denied,
            ReserveOutcome::Unknown,
            Reason::MainReserveDenied,
        ),
        (
            ReserveOutcome::Available,
            ReserveOutcome::Denied,
            Reason::ProbeReserveDenied,
        ),
    ] {
        for close in [CloseResponse::Closed, CloseResponse::Error] {
            let report = run_checked_file_prefix(
                &plan,
                Schedule {
                    main_reserve: main,
                    probe_reserve: probe,
                    close,
                    ..base
                },
                10_000,
            )
            .unwrap();
            compare(&rule, &report, reason);
            assert_eq!(report.reads_consumed, 0);
        }
    }
    // Zero-cap main reserve has no positive allocation to deny. Its actual
    // reachable probe EOF must not be mislabeled as MainReserveDenied.
    let plan = FilePrefixPlan::canonical(0).unwrap();
    let rule = bounded_file_prefix(0);
    let r = run_checked_file_prefix(
        &plan,
        Schedule {
            main_reserve: ReserveOutcome::Denied,
            ..base
        },
        10_000,
    )
    .unwrap();
    compare(&rule, &r, Reason::ProbeEof);
    assert_eq!(r.main_reserved, Some(true));
}

#[test]
fn incomplete_or_faulted_graph_observations_never_enter_terminal_projection() {
    use ReadResponse::{Data, Eof, Unknown};
    let plan = FilePrefixPlan::canonical(1).unwrap();
    let base = schedule(&[Eof]);
    for (s, fuel) in [
        (Schedule { reads: &[], ..base }, 10_000),
        (
            Schedule {
                reads: &[Unknown],
                ..base
            },
            10_000,
        ),
        (
            Schedule {
                reads: &[Data(b"a")],
                ..base
            },
            10_000,
        ),
        (
            Schedule {
                reads: &[Data(b"ab")],
                ..base
            },
            10_000,
        ),
        (
            Schedule {
                reads: &[Data(b"")],
                ..base
            },
            10_000,
        ),
        (
            Schedule {
                open: OpenResponse::Unknown,
                ..base
            },
            10_000,
        ),
        (
            Schedule {
                close: CloseResponse::Unknown,
                ..base
            },
            10_000,
        ),
        (
            Schedule {
                release: ReleaseOutcome::Unknown,
                ..base
            },
            10_000,
        ),
        (base, 1),
    ] {
        let report = run_checked_file_prefix(&plan, s, fuel).unwrap();
        assert!(matches!(
            report.completion,
            Completion::Incomplete(_) | Completion::Fault(_)
        ));
        assert_eq!(observed_reason(&report), None);
        // Never call local `finish` with a caller-provided reason if the actual
        // checked interpreter did not return normally with all resources closed.
    }
}
