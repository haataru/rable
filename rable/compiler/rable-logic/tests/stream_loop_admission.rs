use rable_logic::{StreamProofError as E, verify_bounded_stream};
use rable_mir::byte_buffer::{Exit, Op, Operand as V};
use rable_mir::stream_loop::{StreamLoopPlan, StreamOp};

fn checked(n: u64) -> StreamLoopPlan {
    StreamLoopPlan::canonical(n).unwrap()
}

#[test]
fn all_pilot_bounds_have_an_exact_induction_rule_without_unrolling() {
    for n in 0..=64 {
        let p = checked(n);
        let token = verify_bounded_stream(&p).unwrap();
        assert_eq!(token.plan(), &p);
    }
    let mut invalid = checked(64);
    invalid.limit = 65;
    assert!(matches!(
        verify_bounded_stream(&invalid),
        Err(E::Structural(_))
    ));
}

#[test]
fn actual_plan_not_metadata_authorizes_each_primitive_transition() {
    let mut p = checked(64);
    let ids = p.ids;
    p.blocks[2].ops[0] = StreamOp::LtU64 {
        dest: ids.guard,
        left: V::Local(ids.attempts),
        right: V::U64(65),
    };
    assert!(verify_bounded_stream(&p).is_err());
    p = checked(64);
    p.blocks[3].ops[1] = StreamOp::CheckedIncU64 {
        dest: ids.attempts,
        value: V::U64(0),
    };
    assert!(verify_bounded_stream(&p).is_err());
    p = checked(64);
    p.blocks[3].ops[0] = StreamOp::Buffer(Op::ReadStdinByte {
        byte: ids.status,
        status: ids.byte,
    });
    assert!(verify_bounded_stream(&p).is_err());
    p = checked(64);
    p.blocks[4].ops[0] = StreamOp::Buffer(Op::Push {
        owner: ids.owner,
        byte: V::U8(37),
        success: ids.pushed,
    });
    assert!(verify_bounded_stream(&p).is_err());
    p = checked(64);
    p.blocks[3].exit = Exit::Branch {
        condition: V::Local(ids.good),
        then_block: 7,
        else_block: 4,
    };
    assert!(verify_bounded_stream(&p).is_err());
}

#[test]
fn all_proof_clauses_and_return_paths_are_checked() {
    let mut p = checked(64);
    p.invariants.pop();
    assert!(verify_bounded_stream(&p).is_err());
    p = checked(64);
    p.postconditions.pop();
    assert!(verify_bounded_stream(&p).is_err());
    p = checked(64);
    p.variant.limit = 0;
    assert!(verify_bounded_stream(&p).is_err());
    p = checked(64);
    p.blocks[7].ops.pop();
    assert!(verify_bounded_stream(&p).is_err());
    p = checked(64);
    p.blocks[8].exit = Exit::Goto(2);
    assert!(verify_bounded_stream(&p).is_err());
}

#[test]
fn admission_token_is_immutable_exact_plan_and_not_reused_for_an_edit() {
    let mut p = checked(64);
    let token = verify_bounded_stream(&p).unwrap();
    p.cutpoint.latch = 4;
    assert!(verify_bounded_stream(&p).is_err());
    assert_ne!(token.plan(), &p);
    assert_eq!(token.plan(), &checked(64));
}
#[test]
fn actual_source_pilot_lowers_to_the_same_checked_plan() {
    let source = include_str!("../../rable-mir/tests/fixtures/byte-buffer/bounded-stream-loop.rb");
    let ast = rable_syntax::parse(source).unwrap();
    let plan = rable_mir::stream_loop::lower_source(&ast).unwrap();
    let proof = verify_bounded_stream(&plan).unwrap();
    assert_eq!(proof.plan(), &checked(64));
}
