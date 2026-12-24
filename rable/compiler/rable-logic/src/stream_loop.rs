//! Admission of the separately versioned canonical counted-read pilot.
//! Neither this token nor the local induction rule admits a general CFG.
//! Native and CLI integration must consume this exact checked plan.
use crate::read_prefix_rule::{self, RuleFailure};
use crate::vec_contract::{Fact, Number};
use rable_mir::byte_buffer::{Exit, Op, Operand as V};
use rable_mir::stream_loop::{
    self, Invariant, PlanError, Postcondition, StreamLoopPlan, StreamOp, Variant,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StreamProofError {
    Structural(PlanError),
    /// The typed plan does not implement the independently checked rule.
    Binding,
    Rule(RuleFailure),
}

#[derive(Clone, Debug)]
pub struct VerifiedStreamLoop {
    plan: StreamLoopPlan,
}

impl VerifiedStreamLoop {
    /// Immutable exact IR, including bound, typed formulas and cutpoints.
    pub fn plan(&self) -> &StreamLoopPlan {
        &self.plan
    }
}

fn block(plan: &StreamLoopPlan, index: usize, ops: &[StreamOp], exit: Exit) -> bool {
    plan.blocks
        .get(index)
        .is_some_and(|b| b.ops == ops && b.exit == exit)
}

fn branch(condition: usize, then_block: usize, else_block: usize) -> Exit {
    Exit::Branch {
        condition: V::Local(condition),
        then_block,
        else_block,
    }
}
fn ret(value: V) -> Exit {
    Exit::Return(Some(value))
}

/// Audit the actual primitive operations used to instantiate the induction
/// rule. The MIR structural checker separately checks the canonical shape,
/// scopes, types, declared bounds, invariants and metadata. No assertion
/// from the input plan is assumed merely because it names a cutpoint.
fn bind_rule(plan: &StreamLoopPlan) -> Result<read_prefix_rule::ReadLoopRule, StreamProofError> {
    use StreamOp::{Buffer, CheckedIncU64, LtU64};
    let n = plan.limit;
    let ids = &plan.ids;
    let ok = n<=read_prefix_rule::LOOP_LIMIT
        && plan.blocks.len()==9
        && plan.cutpoint.header==2 && plan.cutpoint.body==3
        && plan.cutpoint.latch==5 && plan.cutpoint.break_from==3 && plan.cutpoint.exit==7
        // Empty sentinel + explicit pre-reserve. The denied branch cannot
        // enter the loop and must drop its empty owner and return zero.
        && block(plan,0,&[
            Buffer(Op::Empty{owner:ids.owner}),
            Buffer(Op::ReserveTo{owner:ids.owner,capacity:V::U64(n),success:ids.reserved}),
        ],branch(ids.reserved,1,8))
        && block(plan,1,&[
            Buffer(Op::Assign{dest:ids.attempts,value:V::U64(0)}),
            Buffer(Op::Assign{dest:ids.byte,value:V::U8(0)}),
        ],Exit::Goto(2))
        // Header guard is the checked attempts<N formula, not a literal
        // success flag or an assertion that the next host read must succeed.
        && block(plan,2,&[
            LtU64{dest:ids.guard,left:V::Local(ids.attempts),right:V::U64(n)},
        ],branch(ids.guard,3,7))
        && block(plan,3,&[
            Buffer(Op::ReadStdinByte{byte:ids.byte,status:ids.status}),
            CheckedIncU64{dest:ids.attempts,value:V::Local(ids.attempts)},
            Buffer(Op::Eq{dest:ids.good,left:V::Local(ids.status),right:V::U8(0)}),
        ],branch(ids.good,4,7))
        // Exactly the fresh read byte is pushed into the sole live owner.
        // The local rule proves the returned push status is true under the
        // guard. Its explicit false arm still contains ordinary cleanup.
        && block(plan,4,&[
            Buffer(Op::Push{owner:ids.owner,byte:V::Local(ids.byte),success:ids.pushed}),
        ],branch(ids.pushed,5,6))
        && block(plan,5,&[],Exit::Goto(2))
        && block(plan,6,&[Buffer(Op::Drop{owner:ids.owner})],ret(V::U64(0)))
        && block(plan,7,&[
            Buffer(Op::Len{owner:ids.owner,dest:ids.length}),
            Buffer(Op::Drop{owner:ids.owner}),
        ],ret(V::Local(ids.length)))
        && block(plan,8,&[Buffer(Op::Drop{owner:ids.owner})],ret(V::U64(0)));
    if !ok {
        return Err(StreamProofError::Binding);
    }
    let invariants = [
        Invariant::AttemptsBound {
            attempts: ids.attempts,
            limit: n,
        },
        Invariant::AttemptsReadCount {
            attempts: ids.attempts,
        },
        Invariant::AttemptsReadOkCount {
            attempts: ids.attempts,
        },
        Invariant::AttemptsLen {
            attempts: ids.attempts,
            owner: ids.owner,
        },
        Invariant::CapExact {
            owner: ids.owner,
            limit: n,
        },
        Invariant::PrefixMatches { owner: ids.owner },
        Invariant::NoNondata,
    ];
    let posts = [
        Postcondition::ResultReadOkCount,
        Postcondition::ReadBound { limit: n },
    ];
    if plan.invariants.len() != invariants.len()
        || !invariants.iter().all(|i| plan.invariants.contains(i))
        || plan.postconditions.len() != posts.len()
        || !posts.iter().all(|p| plan.postconditions.contains(p))
        || plan.variant
            != (Variant {
                attempts: ids.attempts,
                limit: n,
            })
    {
        return Err(StreamProofError::Binding);
    }
    // The audited guard compares the actual attempts local to the same
    // literal bound used by reserve, invariant and variant. Instantiate the
    // universally quantified rule at that literal; no input sample stands
    // in for the arbitrary byte value from ReadStdinByte.
    let mut rule = read_prefix_rule::counted_read();
    rule.guard = Fact::Lt(
        Number::Input { slot: 1, offset: 0 },
        Number::Input { slot: 3, offset: 0 },
    );
    Ok(rule)
}

/// Prove the exact canonical stream-loop plan, not an arbitrary while loop.
/// The rule establishes initiation, all normal read response transitions,
/// exact prefix preservation, infeasibility of the full-push successor,
/// request bound and conditional finite progress. The bound is fixed at
/// this plan's typed literal, and all ordinary return paths explicitly drop
/// the live owner. The external read's response time and abnormal host
/// termination are not proved. This is separate from VerifiedByteBuffer.
pub fn verify_bounded_stream(
    plan: &StreamLoopPlan,
) -> Result<VerifiedStreamLoop, StreamProofError> {
    stream_loop::check(plan).map_err(StreamProofError::Structural)?;
    let rule = bind_rule(plan)?;
    read_prefix_rule::check_rule(&rule).map_err(StreamProofError::Rule)?;
    Ok(VerifiedStreamLoop { plan: plan.clone() })
}
