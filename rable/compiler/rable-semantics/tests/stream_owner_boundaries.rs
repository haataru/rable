use rable_mir::{bulk_stream_loop::BulkStreamPlan, stream_loop::StreamLoopPlan};
use rable_semantics::{
    bulk_stream_reference as bulk,
    byte_vec::{ReleaseOutcome, ReserveOutcome},
    stream_loop_reference::{self as scalar, Exit, Prefix},
};

#[test]
fn scalar_read_and_push_are_separate_and_missing_keeps_the_owner() {
    use scalar::OwnerBoundary as E;
    let plan = StreamLoopPlan::canonical(7).unwrap();
    let schedule = scalar::Schedule {
        reserve: ReserveOutcome::Available,
        reads: &[scalar::ReadOutcome::Byte(0xff)],
        release: ReleaseOutcome::Released,
    };
    let mut trace = Vec::new();
    let report = scalar::observe_checked_stream(&plan, schedule, 100, &mut |event, owner| {
        trace.push((event, owner.cloned()))
    })
    .unwrap();
    assert_eq!(
        report,
        scalar::run_checked_stream(&plan, schedule, 100).unwrap()
    );
    assert_eq!(
        report.completion,
        scalar::Completion::Incomplete(scalar::Incomplete::MissingReadResponse)
    );
    let before = trace[1].1.clone().unwrap();
    let after = Prefix {
        bytes: vec![0xff],
        ..before.clone()
    };
    assert_eq!(before.capacity, 7);
    assert!(before.bytes.is_empty());
    assert_eq!(trace[0].0, E::Empty);
    assert_eq!(trace[0].1.as_ref().unwrap().capacity, 0);
    assert_eq!(
        &trace[1..],
        &[
            (E::Reserved { granted: true }, Some(before.clone())),
            (E::Header { rank: 7 }, Some(before.clone())),
            (E::Request { index: 0 }, Some(before.clone())),
            (
                E::Read {
                    index: 0,
                    reply: scalar::ReadOutcome::Byte(0xff).into()
                },
                Some(before)
            ),
            (
                E::Pushed {
                    index: 0,
                    byte: 255
                },
                Some(after.clone())
            ),
            (E::Header { rank: 6 }, Some(after.clone())),
            (E::Request { index: 1 }, Some(after.clone())),
            (E::Missing { index: 1 }, Some(after.clone())),
        ]
    );
    assert_eq!(report.prefix, Some(after));
    assert!(report.owner_live);
}

#[test]
fn short_bulk_transfer_commits_only_prefix_before_a_missing_or_malformed_read() {
    use bulk::{BulkResponse::Data, OwnerBoundary as E};
    let plan = BulkStreamPlan::canonical(17).unwrap();
    for (reads, stop) in [
        (
            vec![Data(&[255, 0])],
            E::Missing {
                index: 1,
                requested: 15,
            },
        ),
        (
            vec![Data(&[255, 0]), Data(&[])],
            E::Malformed {
                index: 1,
                requested: 15,
                actual: 0,
            },
        ),
        (
            vec![Data(&[255, 0]), Data(&[7; 16])],
            E::Malformed {
                index: 1,
                requested: 15,
                actual: 16,
            },
        ),
    ] {
        let schedule = bulk::Schedule {
            reserve: ReserveOutcome::Available,
            reads: &reads,
            release: ReleaseOutcome::Released,
        };
        let mut trace = Vec::new();
        let report =
            bulk::observe_checked_bulk_stream(&plan, schedule, 100, &mut |event, owner| {
                trace.push((event, owner.cloned()))
            })
            .unwrap();
        assert_eq!(
            report,
            bulk::run_checked_bulk_stream(&plan, schedule, 100).unwrap()
        );
        let before = trace[1].1.clone().unwrap();
        let after = Prefix {
            bytes: vec![255, 0],
            ..before.clone()
        };
        assert_eq!(before.capacity, 17);
        assert!(before.bytes.is_empty());
        assert_eq!(
            &trace[1..],
            &[
                (E::Reserved { granted: true }, Some(before.clone())),
                (E::Header { rank: 17 }, Some(before.clone())),
                (
                    E::Request {
                        index: 0,
                        requested: 17
                    },
                    Some(before)
                ),
                (
                    E::Read {
                        index: 0,
                        requested: 17,
                        actual: 2,
                        response: bulk::ResponseKind::Data
                    },
                    Some(after.clone())
                ),
                (E::Header { rank: 15 }, Some(after.clone())),
                (
                    E::Request {
                        index: 1,
                        requested: 15
                    },
                    Some(after.clone())
                ),
                (stop, Some(after.clone())),
            ]
        );
        assert_eq!(report.total, 2);
        assert_eq!(report.reads.len(), 1);
        assert_eq!(report.prefix, Some(after));
        assert!(report.owner_live);
    }
}

#[test]
fn zero_bound_denial_and_terminal_reads_have_exact_release_order() {
    use bulk::OwnerBoundary as E;
    for (bound, reserve, exit, reads) in [
        (0, ReserveOutcome::Available, Exit::BoundReached, 0),
        (17, ReserveOutcome::Denied, Exit::AllocationDenied, 0),
        (17, ReserveOutcome::Available, Exit::Eof, 1),
    ] {
        let plan = BulkStreamPlan::canonical(bound).unwrap();
        let schedule = bulk::Schedule {
            reserve,
            reads: &[bulk::BulkResponse::Eof, bulk::BulkResponse::Data(&[99])],
            release: ReleaseOutcome::Released,
        };
        let mut trace = Vec::new();
        let report =
            bulk::observe_checked_bulk_stream(&plan, schedule, 100, &mut |event, owner| {
                trace.push((event, owner.cloned()))
            })
            .unwrap();
        assert_eq!(
            report,
            bulk::run_checked_bulk_stream(&plan, schedule, 100).unwrap()
        );
        assert_eq!(report.reads.len(), reads);
        assert_eq!(
            trace
                .iter()
                .filter(|(event, _)| matches!(event, E::Request { .. }))
                .count(),
            reads
        );
        assert_eq!(
            &trace[trace.len() - 2..],
            &[
                (E::BeforeRelease(exit), report.prefix.clone()),
                (E::Released, None)
            ]
        );
        assert!(!report.owner_live);
    }
}
