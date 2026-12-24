use rable_mir::byte_buffer::{Exit as MirExit, Operand};
use rable_mir::stream_loop::{PlanError, StreamLoopPlan};
use rable_semantics::byte_vec::{ReleaseOutcome, ReserveOutcome};
use rable_semantics::stream_loop_reference::{
    Completion, Exit, ReadOutcome, Rejected, Schedule, run_checked_stream,
};

fn schedule(reads: &[ReadOutcome]) -> Schedule<'_> {
    Schedule {
        reserve: ReserveOutcome::Available,
        reads,
        release: ReleaseOutcome::Released,
    }
}

#[test]
fn checked_plan_drives_the_concrete_prefix_and_counts() {
    let plan = StreamLoopPlan::canonical(64).unwrap();
    let mut reads: Vec<_> = (0..64).map(|i| ReadOutcome::Byte((i * 3) as u8)).collect();
    reads.push(ReadOutcome::Error);
    let r = run_checked_stream(&plan, schedule(&reads), 1000).unwrap();
    assert_eq!(r.completion, Completion::Returned(Exit::BoundReached));
    assert_eq!(r.returned_length(), Some(64));
    assert_eq!(r.reads.len(), 64);
    assert_eq!(
        r.prefix.unwrap().bytes,
        (0..64).map(|i| (i * 3) as u8).collect::<Vec<_>>()
    );
    assert!(!r.owner_live);
    let short = run_checked_stream(
        &plan,
        schedule(&[ReadOutcome::Byte(255), ReadOutcome::Eof]),
        100,
    )
    .unwrap();
    assert_eq!(short.completion, Completion::Returned(Exit::Eof));
    assert_eq!(short.returned_length(), Some(1));
    assert_eq!(short.reads.len(), 2);
}

#[test]
fn checked_plan_rejects_mutated_metadata_instead_of_trusting_sample() {
    let mut plan = StreamLoopPlan::canonical(3).unwrap();
    plan.limit = 4;
    assert!(matches!(
        run_checked_stream(&plan, schedule(&[ReadOutcome::Eof]), 100),
        Err(Rejected::TypedPlan(_))
    ));
    let mut plan = StreamLoopPlan::canonical(3).unwrap();
    plan.invariants.pop();
    assert_eq!(
        run_checked_stream(&plan, schedule(&[ReadOutcome::Eof]), 100),
        Err(Rejected::TypedPlan(PlanError::Invariants))
    );
    let mut plan = StreamLoopPlan::canonical(3).unwrap();
    plan.variant.limit = 4;
    assert_eq!(
        run_checked_stream(&plan, schedule(&[ReadOutcome::Eof]), 100),
        Err(Rejected::TypedPlan(PlanError::Variant))
    );
    let mut plan = StreamLoopPlan::canonical(3).unwrap();
    plan.blocks[plan.cutpoint.header].exit = MirExit::Return(Some(Operand::U64(0)));
    assert_eq!(
        run_checked_stream(&plan, schedule(&[ReadOutcome::Eof]), 100),
        Err(Rejected::TypedPlan(PlanError::Graph))
    );
    let mut plan = StreamLoopPlan::canonical(3).unwrap();
    plan.postconditions.clear();
    assert_eq!(
        run_checked_stream(&plan, schedule(&[ReadOutcome::Eof]), 100),
        Err(Rejected::TypedPlan(PlanError::Postconditions))
    );
}
