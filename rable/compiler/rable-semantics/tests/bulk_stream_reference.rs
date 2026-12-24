use rable_mir::bulk_stream_loop::BulkStreamPlan;
use rable_semantics::bulk_stream_reference::{
    BulkResponse, Completion, Cutpoint, Exit, Fault, Incomplete, ReadObservation, Rejected,
    ResponseKind, Schedule, run_checked_bulk_stream,
};
use rable_semantics::byte_vec::{self, ReleaseOutcome, ReserveOutcome};

fn schedule<'a>(reads: &'a [BulkResponse<'a>]) -> Schedule<'a> {
    Schedule {
        reads,
        reserve: ReserveOutcome::Available,
        release: ReleaseOutcome::Released,
    }
}
fn check(
    n: u64,
    reads: &[BulkResponse<'_>],
    fuel: u64,
) -> rable_semantics::bulk_stream_reference::Report {
    run_checked_bulk_stream(
        &BulkStreamPlan::canonical(n).unwrap(),
        schedule(reads),
        fuel,
    )
    .unwrap()
}

#[test]
fn short_transfers_use_exact_remaining_request_and_concatenate_initialized_prefix() {
    let report = check(
        5,
        &[
            BulkResponse::Data(&[0, 255]),
            BulkResponse::Data(&[0xa9]),
            BulkResponse::Eof,
            BulkResponse::Data(&[7]),
        ],
        100,
    );
    assert_eq!(report.completion, Completion::Returned(Exit::Eof));
    assert_eq!(report.returned_length(), Some(3));
    assert_eq!(report.total, 3);
    assert_eq!(report.prefix.as_ref().unwrap().bytes, &[0, 255, 0xa9]);
    assert_eq!(report.prefix.as_ref().unwrap().capacity, 5);
    assert!(!report.owner_live);
    assert_eq!(
        report.reads,
        [
            ReadObservation {
                response: ResponseKind::Data,
                requested: 5,
                actual: 2,
                status: 0,
                bytes: vec![0, 255]
            },
            ReadObservation {
                response: ResponseKind::Data,
                requested: 3,
                actual: 1,
                status: 0,
                bytes: vec![0xa9]
            },
            ReadObservation {
                response: ResponseKind::Eof,
                requested: 2,
                actual: 0,
                status: 1,
                bytes: vec![]
            },
        ]
    );
    assert_eq!(
        report
            .checkpoints
            .iter()
            .filter(|c| c.point == Cutpoint::Header)
            .map(|c| (c.requests, c.total))
            .collect::<Vec<_>>(),
        vec![(0, 0), (1, 2), (2, 3)]
    );
}

#[test]
fn terminal_nondata_never_appends_bytes_and_counts_the_request() {
    for (response, kind, status, exit) in [
        (BulkResponse::Eof, ResponseKind::Eof, 1, Exit::Eof),
        (BulkResponse::Error, ResponseKind::Error, 2, Exit::ReadError),
    ] {
        let report = check(8, &[response, BulkResponse::Data(&[255])], 100);
        assert_eq!(report.completion, Completion::Returned(exit));
        assert_eq!(report.returned_length(), Some(0));
        assert_eq!(
            report.reads,
            &[ReadObservation {
                response: kind,
                requested: 8,
                actual: 0,
                status,
                bytes: vec![]
            }]
        );
        assert!(report.prefix.unwrap().bytes.is_empty());
        assert!(!report.owner_live);
    }
}

#[test]
fn maximum_one_chunk_and_maximum_number_of_short_reads_do_not_probe_after_bound() {
    let payload: Vec<_> = (0..4096).map(|i| (i % 256) as u8).collect();
    let report = check(
        4096,
        &[BulkResponse::Data(&payload), BulkResponse::Error],
        100,
    );
    assert_eq!(report.completion, Completion::Returned(Exit::BoundReached));
    assert_eq!(report.reads.len(), 1);
    assert_eq!(report.prefix.unwrap().bytes, payload);

    let mut reads: Vec<_> = payload
        .iter()
        .map(|b| BulkResponse::Data(std::slice::from_ref(b)))
        .collect();
    reads.push(BulkResponse::Eof);
    let report = check(4096, &reads, 20_000);
    assert_eq!(report.completion, Completion::Returned(Exit::BoundReached));
    assert_eq!(report.total, 4096);
    assert_eq!(report.reads.len(), 4096);
    assert_eq!(report.reads.last().unwrap().requested, 1);
    assert_eq!(report.prefix.unwrap().bytes, payload);
}

#[test]
fn malformed_data_and_missing_schedule_never_mutate_prefix_for_that_request() {
    for invalid in [BulkResponse::Data(&[]), BulkResponse::Data(&[9, 8, 7])] {
        let report = check(3, &[BulkResponse::Data(&[42]), invalid], 100);
        let actual = match invalid {
            BulkResponse::Data(data) => data.len() as u64,
            _ => unreachable!(),
        };
        assert_eq!(
            report.completion,
            Completion::Fault(Fault::MalformedData {
                requested: 2,
                actual
            })
        );
        assert_eq!(report.total, 1);
        assert_eq!(report.reads.len(), 1);
        assert_eq!(report.prefix.unwrap().bytes, &[42]);
        assert!(report.owner_live);
    }
    let report = check(3, &[BulkResponse::Data(&[42])], 100);
    assert_eq!(
        report.completion,
        Completion::Incomplete(Incomplete::MissingReadResponse)
    );
    assert_eq!(report.total, 1);
    assert!(report.owner_live);
    assert_eq!(report.returned_length(), None);
}

#[test]
fn zero_and_reservation_denial_cleanup_without_consuming_schedule() {
    let reads = [BulkResponse::Data(&[1]), BulkResponse::Eof];
    for n in [0, 4] {
        let plan = BulkStreamPlan::canonical(n).unwrap();
        let report = run_checked_bulk_stream(
            &plan,
            Schedule {
                reads: &reads,
                reserve: ReserveOutcome::Denied,
                release: ReleaseOutcome::Unknown,
            },
            10,
        )
        .unwrap();
        assert_eq!(
            report.completion,
            Completion::Returned(if n == 0 {
                Exit::BoundReached
            } else {
                Exit::AllocationDenied
            })
        );
        assert_eq!(report.returned_length(), Some(0));
        assert!(report.reads.is_empty());
        assert_eq!(report.prefix.unwrap().capacity, 0);
        assert!(!report.owner_live);
    }
}

#[test]
fn model_fuel_and_release_failure_are_not_successful_completion() {
    let report = check(4, &[BulkResponse::Data(&[1, 2, 3, 4])], 4);
    // Bulk Data is one atomic modeled read+append: fuel expires before next
    // cutpoint, never midway through publishing its prefix.
    assert_eq!(report.completion, Completion::Incomplete(Incomplete::Fuel));
    assert_eq!(report.total, 4);
    assert_eq!(report.prefix.unwrap().bytes, &[1, 2, 3, 4]);
    assert!(report.owner_live);
    let plan = BulkStreamPlan::canonical(2).unwrap();
    let report = run_checked_bulk_stream(
        &plan,
        Schedule {
            reads: &[BulkResponse::Error],
            reserve: ReserveOutcome::Available,
            release: ReleaseOutcome::Failed,
        },
        100,
    )
    .unwrap();
    assert_eq!(
        report.completion,
        Completion::Fault(Fault::Memory(byte_vec::Fault::MappingReleaseFailed))
    );
    assert!(report.owner_live);
    assert_eq!(report.returned_length(), None);
}

#[test]
fn small_chunk_schedules_match_independently_computed_oracle() {
    let alphabet = [
        BulkResponse::Data(&[0]),
        BulkResponse::Data(&[9, 255]),
        BulkResponse::Eof,
        BulkResponse::Error,
    ];
    for a in alphabet {
        for b in alphabet {
            for n in 0..=4 {
                let responses = [a, b];
                let report = check(n, &responses, 100);
                let mut expected = Vec::new();
                let mut consumed = 0;
                let mut completion = Completion::Returned(Exit::BoundReached);
                while expected.len() < n as usize {
                    let requested = n - expected.len() as u64;
                    match responses.get(consumed) {
                        Some(BulkResponse::Data(bytes)) if bytes.len() as u64 <= requested => {
                            expected.extend_from_slice(bytes);
                            consumed += 1;
                        }
                        Some(BulkResponse::Data(bytes)) => {
                            completion = Completion::Fault(Fault::MalformedData {
                                requested,
                                actual: bytes.len() as u64,
                            });
                            break;
                        }
                        Some(BulkResponse::Eof) => {
                            consumed += 1;
                            completion = Completion::Returned(Exit::Eof);
                            break;
                        }
                        Some(BulkResponse::Error) => {
                            consumed += 1;
                            completion = Completion::Returned(Exit::ReadError);
                            break;
                        }
                        None => {
                            completion = Completion::Incomplete(Incomplete::MissingReadResponse);
                            break;
                        }
                    }
                }
                assert_eq!(report.completion, completion);
                assert_eq!(report.total, expected.len() as u64);
                assert_eq!(report.reads.len(), consumed);
                assert_eq!(report.prefix.unwrap().bytes, expected);
            }
        }
    }
}

#[test]
fn typed_plan_mutations_reject_before_using_the_bound_or_schedule() {
    let mut plan = BulkStreamPlan::canonical(4).unwrap();
    plan.limit = 3;
    assert!(matches!(
        run_checked_bulk_stream(&plan, schedule(&[BulkResponse::Eof]), 100),
        Err(Rejected::TypedPlan(_))
    ));
    let mut plan = BulkStreamPlan::canonical(4).unwrap();
    plan.invariants.pop();
    assert!(matches!(
        run_checked_bulk_stream(&plan, schedule(&[BulkResponse::Eof]), 100),
        Err(Rejected::TypedPlan(_))
    ));
    let mut plan = BulkStreamPlan::canonical(4).unwrap();
    plan.blocks[plan.cutpoint.header].ops.clear();
    assert!(matches!(
        run_checked_bulk_stream(&plan, schedule(&[BulkResponse::Eof]), 100),
        Err(Rejected::TypedPlan(_))
    ));
}
