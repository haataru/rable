use super::{
    Completion, Cutpoint, Exit, Fault, Incomplete, PILOT_MAX, ReadObservation, ReadOutcome,
    Rejected, Schedule, StreamPlan, run_stream,
};
use crate::byte_vec::{self, ReleaseOutcome, ReserveOutcome};

fn plan(n: u64) -> StreamPlan {
    StreamPlan {
        max_bytes: n,
        read_bound: n,
        iteration_bound: n,
    }
}
fn schedule(reads: &[ReadOutcome]) -> Schedule<'_> {
    Schedule {
        reserve: ReserveOutcome::Available,
        reads,
        release: ReleaseOutcome::Released,
    }
}
fn assert_normal(report: &super::Report, exit: Exit, bytes: &[u8]) {
    assert_eq!(report.completion, Completion::Returned(exit));
    assert_eq!(report.returned_length(), Some(bytes.len() as u64));
    assert_eq!(report.prefix.as_ref().unwrap().bytes, bytes);
    assert!(!report.owner_live);
    assert_eq!(
        report.checkpoints.last().unwrap().point,
        Cutpoint::Exit(exit)
    );
}

#[test]
fn zero_iteration_and_allocation_denial_cleanup_without_read() {
    let extra = [ReadOutcome::Byte(99)];
    let report = run_stream(
        plan(0),
        Schedule {
            reserve: ReserveOutcome::Denied,
            reads: &extra,
            release: ReleaseOutcome::Unknown,
        },
        10,
    )
    .unwrap();
    assert_normal(&report, Exit::BoundReached, &[]);
    assert_eq!(report.prefix.as_ref().unwrap().capacity, 0);
    assert!(report.reads.is_empty());
    assert_eq!(report.checkpoints.len(), 2); // header and exit
    let report = run_stream(
        plan(5),
        Schedule {
            reserve: ReserveOutcome::Denied,
            reads: &extra,
            release: ReleaseOutcome::Unknown,
        },
        10,
    )
    .unwrap();
    assert_normal(&report, Exit::AllocationDenied, &[]);
    assert_eq!(report.prefix.as_ref().unwrap().capacity, 0);
    assert!(report.reads.is_empty());
    assert_eq!(report.checkpoints.len(), 1); // no successful loop header
}

#[test]
fn eof_and_error_are_different_normal_responses_with_zero_byte() {
    for (response, status, exit) in [
        (ReadOutcome::Eof, 1, Exit::Eof),
        (ReadOutcome::Error, 2, Exit::ReadError),
    ] {
        let report =
            run_stream(plan(4), schedule(&[response, ReadOutcome::Byte(99)]), 100).unwrap();
        assert_normal(&report, exit, &[]);
        assert_eq!(
            report.reads,
            &[ReadObservation {
                response,
                status,
                byte: 0
            }]
        );
        assert_eq!(report.iterations, 1);
        assert_eq!(report.prefix.as_ref().unwrap().capacity, 4);
        let last = report.checkpoints.last().unwrap();
        assert_eq!((last.reads, last.iterations, last.len), (1, 1, 0));
    }
}

#[test]
fn exact_maximum_bound_has_no_extra_read_and_every_header_is_checked() {
    let mut responses: Vec<_> = (0..PILOT_MAX)
        .map(|i| ReadOutcome::Byte((i * 3) as u8))
        .collect();
    responses.extend([ReadOutcome::Error, ReadOutcome::Byte(99)]);
    let expected: Vec<_> = (0..PILOT_MAX).map(|i| (i * 3) as u8).collect();
    let report = run_stream(plan(PILOT_MAX), schedule(&responses), 1000).unwrap();
    assert_normal(&report, Exit::BoundReached, &expected);
    assert_eq!(report.reads.len() as u64, PILOT_MAX);
    assert_eq!(report.iterations, PILOT_MAX);
    assert_eq!(report.checkpoints.len() as u64, PILOT_MAX + 2);
    for (i, c) in report.checkpoints[..report.checkpoints.len() - 1]
        .iter()
        .enumerate()
    {
        assert_eq!(c.point, Cutpoint::Header);
        assert_eq!(c.reads, i as u64);
        assert_eq!(c.iterations, c.reads);
        assert_eq!(c.len, c.reads);
        assert_eq!(c.capacity, PILOT_MAX);
    }
}

#[test]
fn finite_trace_exhaustion_and_fuel_are_inconclusive_not_eof() {
    let report = run_stream(plan(2), schedule(&[ReadOutcome::Byte(7)]), 100).unwrap();
    assert_eq!(
        report.completion,
        Completion::Incomplete(Incomplete::MissingReadResponse)
    );
    assert_eq!(report.returned_length(), None);
    assert!(report.owner_live);
    assert_eq!(report.prefix.unwrap().bytes, &[7]);
    assert_eq!(report.iterations, 1);
    let no_fuel = run_stream(plan(1), schedule(&[ReadOutcome::Byte(42)]), 0).unwrap();
    assert_eq!(no_fuel.completion, Completion::Incomplete(Incomplete::Fuel));
    assert!(!no_fuel.owner_live);
    // Fuel expires just after the modeled successful read and before the push.
    let partial = run_stream(plan(1), schedule(&[ReadOutcome::Byte(42)]), 4).unwrap();
    assert_eq!(partial.completion, Completion::Incomplete(Incomplete::Fuel));
    assert_eq!(partial.returned_length(), None);
    assert!(partial.owner_live);
    assert_eq!(partial.reads.len(), 1);
    assert!(partial.prefix.unwrap().bytes.is_empty());
}

#[test]
fn dynamic_bounds_fault_before_consuming_any_extra_response() {
    let responses = [ReadOutcome::Byte(1), ReadOutcome::Byte(2), ReadOutcome::Eof];
    for (p, fault) in [
        (
            StreamPlan {
                max_bytes: 3,
                read_bound: 1,
                iteration_bound: 3,
            },
            Fault::ReadBound,
        ),
        (
            StreamPlan {
                max_bytes: 3,
                read_bound: 3,
                iteration_bound: 1,
            },
            Fault::IterationBound,
        ),
    ] {
        let report = run_stream(p, schedule(&responses), 100).unwrap();
        assert_eq!(report.completion, Completion::Fault(fault));
        assert_eq!(report.reads.len(), 1);
        assert_eq!(report.prefix.unwrap().bytes, &[1]);
        assert!(report.owner_live);
        // A shorter successful trace under an insufficient global bound
        // does not change the result of the longer counterexample.
        let short = run_stream(p, schedule(&[ReadOutcome::Eof]), 100).unwrap();
        assert_normal(&short, Exit::Eof, &[]);
    }
}

#[test]
fn cleanup_outcomes_are_not_ordinary_normal_returns_on_positive_capacity() {
    for (release, expected) in [
        (
            ReleaseOutcome::Failed,
            Completion::Fault(Fault::Memory(byte_vec::Fault::MappingReleaseFailed)),
        ),
        (
            ReleaseOutcome::Unknown,
            Completion::Incomplete(Incomplete::Memory(byte_vec::Inconclusive::Release)),
        ),
    ] {
        let report = run_stream(
            plan(1),
            Schedule {
                reserve: ReserveOutcome::Available,
                reads: &[ReadOutcome::Byte(0xff)],
                release,
            },
            100,
        )
        .unwrap();
        assert_eq!(report.completion, expected);
        assert_eq!(report.returned_length(), None);
        assert!(report.owner_live);
        assert_eq!(report.prefix.unwrap().bytes, &[0xff]);
    }
    let report = run_stream(
        plan(1),
        Schedule {
            reserve: ReserveOutcome::Unknown,
            reads: &[],
            release: ReleaseOutcome::Released,
        },
        100,
    )
    .unwrap();
    assert_eq!(
        report.completion,
        Completion::Incomplete(Incomplete::Memory(byte_vec::Inconclusive::Reservation))
    );
    assert!(report.reads.is_empty());
}

#[test]
fn exhaustively_compare_small_response_schedules_with_independent_oracle() {
    let alphabet = [
        ReadOutcome::Byte(0),
        ReadOutcome::Byte(255),
        ReadOutcome::Eof,
        ReadOutcome::Error,
    ];
    for a in alphabet {
        for b in alphabet {
            for c in alphabet {
                let responses = [a, b, c];
                for n in 0..=4 {
                    let report = run_stream(plan(n), schedule(&responses), 100).unwrap();
                    let mut expected = Vec::new();
                    let mut consumed = 0;
                    let mut completion = Completion::Returned(Exit::BoundReached);
                    while expected.len() < n as usize {
                        match responses.get(consumed) {
                            Some(ReadOutcome::Byte(b)) => {
                                expected.push(*b);
                                consumed += 1;
                            }
                            Some(ReadOutcome::Eof) => {
                                consumed += 1;
                                completion = Completion::Returned(Exit::Eof);
                                break;
                            }
                            Some(ReadOutcome::Error) => {
                                consumed += 1;
                                completion = Completion::Returned(Exit::ReadError);
                                break;
                            }
                            None => {
                                completion =
                                    Completion::Incomplete(Incomplete::MissingReadResponse);
                                break;
                            }
                        }
                    }
                    assert_eq!(report.completion, completion);
                    assert_eq!(report.reads.len(), consumed);
                    assert_eq!(report.prefix.as_ref().unwrap().bytes, expected);
                    assert_eq!(
                        report.owner_live,
                        !matches!(completion, Completion::Returned(_))
                    );
                    for (event, response) in report.reads.iter().zip(responses) {
                        assert_eq!(*event, ReadObservation::from(response));
                    }
                }
            }
        }
    }
}

#[test]
fn limits_above_the_staged_profile_reject_instead_of_sampling() {
    for p in [
        plan(65),
        StreamPlan {
            max_bytes: 1,
            read_bound: 65,
            iteration_bound: 1,
        },
        StreamPlan {
            max_bytes: 1,
            read_bound: 1,
            iteration_bound: 65,
        },
    ] {
        assert_eq!(
            run_stream(p, schedule(&[]), 100),
            Err(Rejected::OutsidePilot)
        );
    }
}
