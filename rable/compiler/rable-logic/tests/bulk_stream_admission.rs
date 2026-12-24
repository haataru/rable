use rable_logic::{BulkStreamProofError as E, verify_bounded_bulk_stream};
use rable_mir::bulk_stream_loop::{BulkStreamOp, BulkStreamPlan};
use rable_mir::byte_buffer::{Exit, Operand as V};
use rable_mir::stream_loop::StreamOp;

fn plan(n: u64) -> BulkStreamPlan {
    BulkStreamPlan::canonical(n).unwrap()
}

#[test]
fn literal_boundary_plans_have_a_universal_partial_count_proof() {
    // The proof is one symbolic step induction, not 4096 unrollings or
    // enumerating every possible byte block and partial response count.
    for n in [0, 1, 2, 63, 64, 255, 256, 1024, 4095, 4096] {
        let p = plan(n);
        let token = verify_bounded_bulk_stream(&p).unwrap();
        assert_eq!(token.plan(), &p);
    }
    let mut invalid = plan(4096);
    invalid.limit = 4097;
    assert!(matches!(
        verify_bounded_bulk_stream(&invalid),
        Err(E::Structural(_))
    ));
}

#[test]
fn request_and_actual_count_operands_cannot_be_substituted() {
    let mut p = plan(4096);
    let ids = p.ids;
    p.blocks[2].ops[0] = BulkStreamOp::Base(StreamOp::LtU64 {
        dest: ids.guard,
        left: V::Local(ids.total),
        right: V::U64(4097),
    });
    assert!(verify_bounded_bulk_stream(&p).is_err());
    p = plan(4096);
    p.blocks[3].ops[0] = BulkStreamOp::CheckedSubU64 {
        dest: ids.requested,
        left: V::Local(ids.total),
        right: V::U64(4096),
    };
    assert!(verify_bounded_bulk_stream(&p).is_err());
    p = plan(4096);
    p.blocks[3].ops[1] = BulkStreamOp::ReadBulkStdin {
        owner: ids.owner,
        requested: V::U64(4096),
        actual: ids.actual,
        status: ids.status,
    };
    assert!(verify_bounded_bulk_stream(&p).is_err());
    p = plan(4096);
    p.blocks[4].ops[0] = BulkStreamOp::CheckedAddU64 {
        dest: ids.total,
        left: V::Local(ids.total),
        right: V::Local(ids.requested),
    };
    assert!(verify_bounded_bulk_stream(&p).is_err());
    p = plan(4096);
    p.blocks[3].exit = Exit::Branch {
        condition: V::Local(ids.good),
        then_block: 6,
        else_block: 4,
    };
    assert!(verify_bounded_bulk_stream(&p).is_err());
}

#[test]
fn proof_and_cleanup_clauses_are_not_untrusted_flags() {
    let mut p = plan(4096);
    p.invariants.pop();
    assert!(verify_bounded_bulk_stream(&p).is_err());
    p = plan(4096);
    p.postconditions.pop();
    assert!(verify_bounded_bulk_stream(&p).is_err());
    p = plan(4096);
    p.variant.limit = 64;
    assert!(verify_bounded_bulk_stream(&p).is_err());
    p = plan(4096);
    p.blocks[6].ops.pop();
    assert!(verify_bounded_bulk_stream(&p).is_err());
    p = plan(4096);
    p.blocks[7].exit = Exit::Goto(2);
    assert!(verify_bounded_bulk_stream(&p).is_err());
}

#[test]
fn exact_token_cannot_be_reused_after_plan_mutation() {
    let mut p = plan(4096);
    let token = verify_bounded_bulk_stream(&p).unwrap();
    p.cutpoint.latch = 4;
    assert!(verify_bounded_bulk_stream(&p).is_err());
    assert_ne!(token.plan(), &p);
    assert_eq!(token.plan(), &plan(4096));
}

#[test]
fn actual_bulk_source_lowers_to_exact_proven_plan() {
    let source = include_str!("../../rable-mir/tests/fixtures/byte-buffer/bulk-stream-loop.rb");
    let ast = rable_syntax::parse(source).unwrap();
    let candidate = rable_mir::bulk_stream_loop::lower_source(&ast).unwrap();
    let proof = verify_bounded_bulk_stream(&candidate).unwrap();
    assert_eq!(proof.plan(), &plan(candidate.limit));
}
#[test]
fn independent_reference_observes_exact_partial_prefix_of_the_proven_plan() {
    use rable_semantics::bulk_stream_reference::{
        BulkResponse, Completion, Exit, Schedule, run_checked_bulk_stream,
    };
    use rable_semantics::byte_vec::{ReleaseOutcome, ReserveOutcome};
    let proof = verify_bounded_bulk_stream(&plan(4096)).unwrap();
    let all: Vec<u8> = (0..4096).map(|i| (i as u8).wrapping_mul(173)).collect();
    // Several short chunks followed by a large final transfer; a trailing
    // EOF must not be issued/read when the byte bound is reached.
    let schedule = [
        BulkResponse::Data(&all[..1]),
        BulkResponse::Data(&all[1..18]),
        BulkResponse::Data(&all[18..318]),
        BulkResponse::Data(&all[318..]),
        BulkResponse::Eof,
    ];
    let report = run_checked_bulk_stream(
        proof.plan(),
        Schedule {
            reserve: ReserveOutcome::Available,
            reads: &schedule,
            release: ReleaseOutcome::Released,
        },
        20_000,
    )
    .unwrap();
    assert_eq!(report.completion, Completion::Returned(Exit::BoundReached));
    assert_eq!(report.returned_length(), Some(4096));
    assert_eq!(report.prefix.unwrap().bytes, all);
    assert_eq!(
        report
            .reads
            .iter()
            .map(|r| (r.requested, r.actual))
            .collect::<Vec<_>>(),
        vec![(4096, 1), (4095, 17), (4078, 300), (3778, 3778)]
    );
    assert!(!report.owner_live);
    for len in [0, 1, 63, 255, 256, 1024, 4095] {
        for (end, exit) in [
            (BulkResponse::Eof, Exit::Eof),
            (BulkResponse::Error, Exit::ReadError),
        ] {
            let reads = if len == 0 {
                vec![end]
            } else {
                vec![BulkResponse::Data(&all[..len]), end]
            };
            let report = run_checked_bulk_stream(
                proof.plan(),
                Schedule {
                    reserve: ReserveOutcome::Available,
                    reads: &reads,
                    release: ReleaseOutcome::Released,
                },
                20_000,
            )
            .unwrap();
            assert_eq!(report.completion, Completion::Returned(exit));
            assert_eq!(report.returned_length(), Some(len as u64));
            assert_eq!(report.prefix.unwrap().bytes, &all[..len]);
            let terminal = report.reads.last().unwrap();
            assert_eq!(terminal.actual, 0);
            assert_eq!(terminal.requested, 4096 - len as u64);
            assert!(!report.owner_live);
        }
    }
    let denied = run_checked_bulk_stream(
        proof.plan(),
        Schedule {
            reserve: ReserveOutcome::Denied,
            reads: &[],
            release: ReleaseOutcome::Released,
        },
        1000,
    )
    .unwrap();
    assert_eq!(
        denied.completion,
        Completion::Returned(Exit::AllocationDenied)
    );
    assert_eq!(denied.returned_length(), Some(0));
    assert!(denied.reads.is_empty());
    assert!(!denied.owner_live);
}
