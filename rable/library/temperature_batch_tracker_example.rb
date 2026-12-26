mod outcome;
mod temperature_token;
mod temperature_line;
mod line_accumulator;
mod temperature_line_event;
mod temperature_tracker;
mod temperature_batch_tracker;
use crate::outcome::Result;
use crate::temperature_line::Batch;
use crate::temperature_line::LINE_TOO_LONG;
use crate::line_accumulator::LineState;
use crate::temperature_tracker::start;
use crate::temperature_batch_tracker::BatchTransition;
use crate::temperature_batch_tracker::RejectedBatch;
use crate::temperature_batch_tracker::apply_batch;
use crate::temperature_batch_tracker::apply_completed;
use crate::temperature_batch_tracker::apply_decoded;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    let s = start(20,80);
    let a = apply_batch(s,[50,81,0,0],2);
    assert(!a.opened && a.first == 2 && a.next.streak == 1);
    // The pair is split at the line boundary. The first NEW opening is index
    // zero; subsequent readings still update the final streak.
    let b = apply_batch(a.next,[92,100,0,0],4);
    assert(b.opened && b.first == 0 && b.above && b.next.streak == -2);
    let typed = apply_decoded(a.next,Result::<Batch,u8>::Ok(new Batch {readings:[92,100,0,0],used:4}));
    assert(is_variant(typed,Result::<BatchTransition,RejectedBatch>::Ok));
    let t = payload(typed,Result::<BatchTransition,RejectedBatch>::Ok,0);
    assert(t.opened && t.first == 0 && t.above && t.next.streak == -2);
    // Empty accepted batch does not interrupt an alarm.
    let e = apply_batch(b.next,[99,99,99,99],0);
    assert(!e.opened && e.first == 0 && e.next.streak == -2);
    // Reject a late invalid token transactionally.
    let bad = apply_decoded(e.next,Result::<Batch,u8>::Err(1));
    assert(is_variant(bad,Result::<BatchTransition,RejectedBatch>::Err));
    assert(payload(bad,Result::<BatchTransition,RejectedBatch>::Err,0).next.streak == -2);
    // The actual completed-line decoder must reject an overlong line, even
    // with an otherwise valid retained prefix.
    let line = new LineState {bytes:[32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32],
        used:16,overlong:true,ready:true};
    let rejected = apply_completed(e.next,line);
    assert(is_variant(rejected,Result::<BatchTransition,RejectedBatch>::Err));
    assert(payload(rejected,Result::<BatchTransition,RejectedBatch>::Err,0).error == LINE_TOO_LONG);
    assert(payload(rejected,Result::<BatchTransition,RejectedBatch>::Err,0).next.streak == -2);
    return 42;
}
