//! Admission bridge for the separately versioned canonical bulk read loop.
//! The existing single-byte pilot and closed CFG token remain unchanged.
use crate::bulk_prefix_rule::{self, Failure};
use rable_mir::bulk_stream_loop::{
    self, BulkInvariant, BulkPostcondition, BulkStreamOp, BulkStreamPlan, BulkVariant,
};
use rable_mir::byte_buffer::{Exit, Op, Operand as V};
use rable_mir::stream_loop::{PlanError, StreamOp};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BulkStreamProofError {
    Structural(PlanError),
    Binding,
    Rule(Failure),
}

#[derive(Clone, Debug)]
pub struct VerifiedBulkStreamLoop {
    plan: BulkStreamPlan,
}
impl VerifiedBulkStreamLoop {
    pub fn plan(&self) -> &BulkStreamPlan {
        &self.plan
    }
}

fn block(plan: &BulkStreamPlan, index: usize, ops: &[BulkStreamOp], exit: Exit) -> bool {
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
fn ret(v: V) -> Exit {
    Exit::Return(Some(v))
}

/// Bind every primitive of the intended induction step to actual checked
/// local IDs and operands. The structural checker reconstructs the complete
/// canonical typed graph; this second check explicitly maps those
/// operations to the proof rule's numeric/sequence relation.
fn bind_rule(plan: &BulkStreamPlan) -> Result<bulk_prefix_rule::BulkRule, BulkStreamProofError> {
    use BulkStreamOp::{Base, CheckedAddU64, CheckedSubU64, ReadBulkStdin};
    use StreamOp::{Buffer, LtU64};
    let n = plan.limit;
    let ids = &plan.ids;
    let op = |op| Base(Buffer(op));
    let ok = n<=bulk_prefix_rule::MAX_BULK_BOUND && plan.blocks.len()==8
        && plan.cutpoint.header==2 && plan.cutpoint.body==3
        && plan.cutpoint.latch==5 && plan.cutpoint.break_from==3 && plan.cutpoint.exit==6
        && block(plan,0,&[
            op(Op::Empty{owner:ids.owner}),
            op(Op::ReserveTo{owner:ids.owner,capacity:V::U64(n),success:ids.reserved}),
        ],branch(ids.reserved,1,7))
        && block(plan,1,&[
            op(Op::Assign{dest:ids.total,value:V::U64(0)}),
            op(Op::Assign{dest:ids.actual,value:V::U64(0)}),
        ],Exit::Goto(2))
        && block(plan,2,&[
            Base(LtU64{dest:ids.guard,left:V::Local(ids.total),right:V::U64(n)}),
        ],branch(ids.guard,3,6))
        && block(plan,3,&[
            CheckedSubU64{dest:ids.requested,left:V::U64(n),right:V::Local(ids.total)},
            ReadBulkStdin{owner:ids.owner,requested:V::Local(ids.requested),actual:ids.actual,status:ids.status},
            op(Op::Eq{dest:ids.good,left:V::Local(ids.status),right:V::U8(0)}),
        ],branch(ids.good,4,6))
        // DATA only: total advances by the actual arbitrary count,
        // never the requested maximum.
        && block(plan,4,&[
            CheckedAddU64{dest:ids.total,left:V::Local(ids.total),right:V::Local(ids.actual)},
        ],Exit::Goto(5))
        && block(plan,5,&[],Exit::Goto(2))
        && block(plan,6,&[op(Op::Len{owner:ids.owner,dest:ids.length}),op(Op::Drop{owner:ids.owner})],
            ret(V::Local(ids.length)))
        && block(plan,7,&[op(Op::Drop{owner:ids.owner})],ret(V::U64(0)));
    if !ok {
        return Err(BulkStreamProofError::Binding);
    }
    let invariants = [
        BulkInvariant::TotalBound {
            total: ids.total,
            limit: n,
        },
        BulkInvariant::TotalReadByteCount { total: ids.total },
        BulkInvariant::RequestsWithinTotal { total: ids.total },
        BulkInvariant::TotalLen {
            total: ids.total,
            owner: ids.owner,
        },
        BulkInvariant::CapExact {
            owner: ids.owner,
            limit: n,
        },
        BulkInvariant::PrefixMatches { owner: ids.owner },
        BulkInvariant::NoNondata,
    ];
    let posts = [
        BulkPostcondition::ResultReadByteCount,
        BulkPostcondition::ReadBound { limit: n },
    ];
    if plan.invariants.len() != invariants.len()
        || !invariants.iter().all(|i| plan.invariants.contains(i))
        || plan.postconditions.len() != posts.len()
        || !posts.iter().all(|p| plan.postconditions.contains(p))
        || plan.variant
            != (BulkVariant {
                total: ids.total,
                limit: n,
            })
    {
        return Err(BulkStreamProofError::Binding);
    }
    // Actual typed guard total<N, subtract N-total, one read and exact
    // post-read total+=actual instantiate the general symbolic numeric rule
    // at this plan's N. The rule quantifies over all legal partial counts
    // and exact arbitrary byte blocks, not sampled host responses.
    Ok(bulk_prefix_rule::bounded_bulk_read())
}

/// Check the exact first bulk-stdin pilot plan under the modeled host read
/// relation. The proof covers prefix/length/total agreement, every normal
/// partial-count response, bounded requests and decreasing N-total on
/// recurrent edges, plus the typed explicit ordinary-return cleanup.
/// No wall-clock termination or native-equivalence theorem is implied.
pub fn verify_bounded_bulk_stream(
    plan: &BulkStreamPlan,
) -> Result<VerifiedBulkStreamLoop, BulkStreamProofError> {
    bulk_stream_loop::check(plan).map_err(BulkStreamProofError::Structural)?;
    let rule = bind_rule(plan)?;
    bulk_prefix_rule::check_rule(&rule).map_err(BulkStreamProofError::Rule)?;
    Ok(VerifiedBulkStreamLoop { plan: plan.clone() })
}
