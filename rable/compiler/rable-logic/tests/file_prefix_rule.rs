use rable_logic::{bulk_prefix_rule as bulk, file_prefix_rule::*};

#[test]
fn exact_eleven_transport_lifecycles_and_close_precedence() {
    use Acquisition::{CompletePrefix as Complete, Failed};
    use CloseOutcome::{Closed, Error};
    use ReadPhase::{FullThenProbe, MainTerminal, None as NoReads};
    use RoleSnapshot::{
        Absent as A, Empty as E, LiteralPath as P, LiteralPathPrefix as Partial,
        MainAcknowledgedPrefix as M, ProbeByte as B,
    };
    use TransportFailure::{AllocationDenied, InvalidPath, OpenDenied, Oversize, ReadError};
    // Independent literal transport table: each row records the final
    // initialized contents of path, main, probe before their respective drops.
    let rows = [
        (
            Reason::PathReserveDenied,
            Failed(AllocationDenied),
            false,
            false,
            NoReads,
            [1, 0, 0],
            [E, A, A],
        ),
        (
            Reason::PathPushDenied,
            Failed(AllocationDenied),
            false,
            false,
            NoReads,
            [1, 0, 0],
            [Partial, A, A],
        ),
        (
            Reason::InvalidPath,
            Failed(InvalidPath),
            false,
            false,
            NoReads,
            [1, 0, 0],
            [P, A, A],
        ),
        (
            Reason::OpenDenied,
            Failed(OpenDenied),
            true,
            false,
            NoReads,
            [1, 0, 0],
            [P, A, A],
        ),
        (
            Reason::MainReserveDenied,
            Failed(AllocationDenied),
            true,
            true,
            NoReads,
            [1, 1, 0],
            [P, E, A],
        ),
        (
            Reason::ProbeReserveDenied,
            Failed(AllocationDenied),
            true,
            true,
            NoReads,
            [1, 1, 1],
            [P, E, E],
        ),
        (
            Reason::MainEof,
            Complete,
            true,
            true,
            MainTerminal,
            [1, 1, 1],
            [P, M, E],
        ),
        (
            Reason::MainError,
            Failed(ReadError),
            true,
            true,
            MainTerminal,
            [1, 1, 1],
            [P, M, E],
        ),
        (
            Reason::ProbeData,
            Failed(Oversize),
            true,
            true,
            FullThenProbe,
            [1, 1, 1],
            [P, M, B],
        ),
        (
            Reason::ProbeEof,
            Complete,
            true,
            true,
            FullThenProbe,
            [1, 1, 1],
            [P, M, E],
        ),
        (
            Reason::ProbeError,
            Failed(ReadError),
            true,
            true,
            FullThenProbe,
            [1, 1, 1],
            [P, M, E],
        ),
    ];
    for n in 0..=16 {
        check_rule(&bounded_file_prefix(n)).unwrap();
    }
    let rule = bounded_file_prefix(16);
    assert_eq!(rule.path, *b"input.txt");
    assert_eq!(rule.exits.len(), rows.len());
    for (reason, acquisition, attempted, opened, phase, roles, snapshots) in rows {
        let edge = rule.exits.iter().find(|row| row.reason == reason).unwrap();
        assert_eq!(edge.acquisition, acquisition);
        assert_eq!(
            (edge.open_attempted, edge.file_opened, edge.read_phase),
            (attempted, opened, phase)
        );
        assert_eq!(
            (edge.created, edge.dropped, edge.snapshots),
            (roles, roles, snapshots)
        );
        assert_eq!(edge.close_attempts, u8::from(opened));
        assert_eq!(edge.copy_prefix_before_drop, acquisition == Complete);
        let expected = match acquisition {
            Complete => Terminal::SnapshotReady,
            Failed(reason) => Terminal::Failed(reason),
        };
        if opened {
            assert_eq!(finish(&rule, reason, Some(Closed)), Ok(expected));
            assert_eq!(finish(&rule, reason, Some(Error)), Ok(Terminal::CloseError));
            assert_eq!(
                finish(&rule, reason, None),
                Err(Failure::ClosePresence(reason))
            );
        } else {
            assert_eq!(finish(&rule, reason, None), Ok(expected));
            assert_eq!(
                finish(&rule, reason, Some(Closed)),
                Err(Failure::ClosePresence(reason))
            );
            assert_eq!(
                finish(&rule, reason, Some(Error)),
                Err(Failure::ClosePresence(reason))
            );
        }
    }
}

#[test]
fn exact_probe_is_distinct_positive_and_only_eof_completes() {
    let rule = bounded_file_prefix(0);
    use Acquisition::{CompletePrefix, Failed};
    use PrefixRelation::{AppendFreshProbeByte, Preserved};
    let rows = [
        (
            ProbeResponse::Data,
            0,
            1,
            AppendFreshProbeByte,
            true,
            Failed(TransportFailure::Oversize),
        ),
        (ProbeResponse::Eof, 1, 0, Preserved, true, CompletePrefix),
        (
            ProbeResponse::Error,
            2,
            0,
            Preserved,
            false,
            Failed(TransportFailure::ReadError),
        ),
    ];
    assert_eq!(
        (
            rule.probe.requested,
            rule.probe.capacity,
            rule.probe.initialized
        ),
        (1, 1, 0)
    );
    assert!(rule.probe.after_full_header_only && rule.probe.distinct_probe);
    for (response, status, actual, probe, cursor_known, acquisition) in rows {
        let edge = rule
            .probe
            .responses
            .iter()
            .find(|r| r.response == response)
            .unwrap();
        assert_eq!(
            (
                edge.status,
                edge.actual,
                edge.main,
                edge.probe,
                edge.acknowledged_probe
            ),
            (status, actual, Preserved, probe, probe)
        );
        assert_eq!(
            (edge.cursor_known, edge.acquisition),
            (cursor_known, acquisition)
        );
        assert!(edge.file_live && edge.preserves_capacities_and_identities);
    }
}

#[test]
fn prefix_arithmetic_and_probe_relations_fail_closed() {
    assert_eq!(check_rule(&bounded_file_prefix(17)), Err(Failure::Bound));
    let mut bad = bounded_file_prefix(4);
    bad.path[0] = b'x';
    assert_eq!(check_rule(&bad), Err(Failure::Path));
    let mut bad = bounded_file_prefix(4);
    bad.main.requested = bulk::Expr::Constant(0);
    assert_eq!(
        check_rule(&bad),
        Err(Failure::Arithmetic(bulk::Failure::Refuted(
            bulk::Stage::Request
        )))
    );
    for mutation in 0..6 {
        let mut bad = bounded_file_prefix(4);
        match mutation {
            0 => bad.probe.requested = 0,
            1 => bad.probe.requested = 2,
            2 => bad.probe.capacity = 2,
            3 => bad.probe.initialized = 1,
            4 => bad.probe.distinct_probe = false,
            _ => bad.probe.after_full_header_only = false,
        }
        assert_eq!(check_rule(&bad), Err(Failure::ProbeShape));
    }
    let mut bad = bounded_file_prefix(4);
    bad.probe.responses.pop();
    assert_eq!(check_rule(&bad), Err(Failure::ProbeResponses));
    let mut bad = bounded_file_prefix(4);
    bad.probe.responses[1] = bad.probe.responses[0];
    assert_eq!(check_rule(&bad), Err(Failure::ProbeResponses));
    for mutation in 0..8 {
        let mut bad = bounded_file_prefix(4);
        let edge = &mut bad.probe.responses[0];
        match mutation {
            0 => edge.status = 1,
            1 => edge.actual = 0,
            2 => edge.main = PrefixRelation::AppendFreshProbeByte,
            3 => edge.probe = PrefixRelation::Preserved,
            4 => edge.acknowledged_probe = PrefixRelation::Preserved,
            5 => edge.preserves_capacities_and_identities = false,
            6 => edge.file_live = false,
            _ => edge.acquisition = Acquisition::CompletePrefix,
        }
        assert_eq!(
            check_rule(&bad),
            Err(Failure::ProbeRelation(ProbeResponse::Data))
        );
    }
    let mut bad = bounded_file_prefix(4);
    bad.probe.responses[2].cursor_known = true;
    assert_eq!(
        check_rule(&bad),
        Err(Failure::ProbeRelation(ProbeResponse::Error))
    );
}

#[test]
fn incomplete_lifecycle_or_close_cannot_create_ready_snapshot() {
    let mut bad = bounded_file_prefix(4);
    bad.exits.pop();
    assert_eq!(check_rule(&bad), Err(Failure::ExitCoverage));
    let mut bad = bounded_file_prefix(4);
    bad.exits[1] = bad.exits[0];
    assert_eq!(check_rule(&bad), Err(Failure::ExitCoverage));
    for mutation in 0..8 {
        let mut bad = bounded_file_prefix(4);
        let edge = bad
            .exits
            .iter_mut()
            .find(|row| row.reason == Reason::MainEof)
            .unwrap();
        match mutation {
            0 => edge.open_attempted = false,
            1 => edge.file_opened = false,
            2 => edge.close_attempts = 0,
            3 => edge.read_phase = ReadPhase::None,
            4 => edge.created[1] = 0,
            5 => edge.dropped[2] = 0,
            6 => edge.snapshots[1] = RoleSnapshot::ProbeByte,
            _ => edge.copy_prefix_before_drop = false,
        }
        assert_eq!(
            check_rule(&bad),
            Err(Failure::ExitRelation(Reason::MainEof))
        );
    }
    for reason in [
        Reason::PathReserveDenied,
        Reason::MainError,
        Reason::ProbeData,
        Reason::ProbeError,
    ] {
        let mut bad = bounded_file_prefix(4);
        let edge = bad
            .exits
            .iter_mut()
            .find(|row| row.reason == reason)
            .unwrap();
        edge.acquisition = Acquisition::CompletePrefix;
        edge.copy_prefix_before_drop = true;
        assert_eq!(
            finish(&bad, reason, Some(CloseOutcome::Closed)),
            Err(Failure::ExitRelation(reason))
        );
    }
    for mutation in 0..5 {
        let mut bad = bounded_file_prefix(4);
        match mutation {
            0 => bad.close.success_preserves_acquisition = false,
            1 => bad.close.failure_is_close_error = false,
            2 => bad.close.consumes_on_success = false,
            3 => bad.close.consumes_on_error = false,
            _ => bad.close.blocks_snapshot_on_error = false,
        }
        assert_eq!(
            finish(&bad, Reason::ProbeEof, Some(CloseOutcome::Error)),
            Err(Failure::Close)
        );
    }
}

#[test]
fn packed_snapshot_matches_independent_lane_arithmetic_and_zero_suffix() {
    for n in 0..=16u64 {
        for used in 0..=n {
            for seed in [0u8, 1, 0x80, 0xff] {
                let bytes: Vec<_> = (0..used as u8).map(|i| seed.wrapping_add(i)).collect();
                // Independent direct lane arithmetic, not from_le_bytes.
                let mut want = PackedPrefix { lo: 0, hi: 0, used };
                for (i, &byte) in bytes.iter().enumerate() {
                    let lane = if i < 8 { &mut want.lo } else { &mut want.hi };
                    *lane |= u64::from(byte) << (8 * (i % 8));
                }
                assert_eq!(pack_snapshot(n, &bytes), Ok(want));
                check_packed_snapshot(n, &bytes, want).unwrap();
                let wrong = PackedPrefix {
                    used: used + 1,
                    ..want
                };
                assert_eq!(
                    check_packed_snapshot(n, &bytes, wrong),
                    Err(Failure::SnapshotWords)
                );
                let wrong = PackedPrefix {
                    lo: want.lo ^ 1,
                    ..want
                };
                assert_eq!(
                    check_packed_snapshot(n, &bytes, wrong),
                    Err(Failure::SnapshotWords)
                );
                let wrong = PackedPrefix {
                    hi: want.hi ^ 1,
                    ..want
                };
                assert_eq!(
                    check_packed_snapshot(n, &bytes, wrong),
                    Err(Failure::SnapshotWords)
                );
            }
        }
    }
    assert_eq!(pack_snapshot(17, &[]), Err(Failure::SnapshotExtent));
    assert_eq!(pack_snapshot(0, &[1]), Err(Failure::SnapshotExtent));
    assert_eq!(pack_snapshot(16, &[0; 17]), Err(Failure::SnapshotExtent));
}
