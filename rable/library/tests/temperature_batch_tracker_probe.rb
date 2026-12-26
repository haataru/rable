mod outcome;
mod temperature_token;
mod temperature_line;
mod temperature_line_transport;
mod line_accumulator;
mod temperature_line_event;
mod temperature_tracker;
mod temperature_batch_tracker;
use crate::outcome::Result;
use crate::temperature_line::Batch;
use crate::temperature_line_transport::unpack_line_words;
use crate::line_accumulator::LineState;
use crate::temperature_tracker::Tracker;
use crate::temperature_batch_tracker::BatchTransition;
use crate::temperature_batch_tracker::RejectedBatch;
use crate::temperature_batch_tracker::apply_decoded;
use crate::temperature_batch_tracker::apply_completed;

#[verified]
#[total]
fn view(r:Result<BatchTransition,RejectedBatch>, selector:u64) -> u64
    requires { !is_variant(r,Result::<BatchTransition,RejectedBatch>::Ok) ||
        (-2 <= payload(r,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak &&
        payload(r,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak <= 2 &&
        payload(r,Result::<BatchTransition,RejectedBatch>::Ok,0).next.low == 20 &&
        payload(r,Result::<BatchTransition,RejectedBatch>::Ok,0).next.high == 80) }
    requires { !is_variant(r,Result::<BatchTransition,RejectedBatch>::Err) ||
        (-2 <= payload(r,Result::<BatchTransition,RejectedBatch>::Err,0).next.streak &&
        payload(r,Result::<BatchTransition,RejectedBatch>::Err,0).next.streak <= 2 &&
        payload(r,Result::<BatchTransition,RejectedBatch>::Err,0).next.low == 20 &&
        payload(r,Result::<BatchTransition,RejectedBatch>::Err,0).next.high == 80) }
{
    match r {
        Result::<BatchTransition,RejectedBatch>::Ok(t) => {
            if selector == 0 { return 0; }
            if selector == 1 { return cast::<u64>(t.next.streak+2); }
            if selector == 2 { return cast::<u64>(t.next.low); }
            if selector == 3 { return cast::<u64>(t.next.high); }
            if selector == 4 { return t.count; }
            if selector == 5 {
                if t.opened { return 1; }
                return 0;
            }
            if selector == 6 { return t.first; }
            if t.above { return 1; }
            return 0;
        },
        Result::<BatchTransition,RejectedBatch>::Err(e) => {
            if selector == 0 { return cast::<u64>(e.error); }
            if selector == 1 { return cast::<u64>(e.next.streak+2); }
            if selector == 2 { return cast::<u64>(e.next.low); }
            if selector == 3 { return cast::<u64>(e.next.high); }
            return 0;
        },
    }
}

#[verified]
#[total]
fn exercise_decoded(streak:i8,a:i16,b:i16,c:i16,d:i16,used:u64,selector:u64) -> u64 {
    if streak < -2 || streak > 2 || used > 4 { return 255; }
    let previous = new Tracker {low:20,high:80,streak};
    let batch = new Batch {readings:[a,b,c,d],used};
    return view(apply_decoded(previous,Result::<Batch,u8>::Ok(batch)),selector);
}

#[verified]
#[total]
fn exercise_completed(streak:i8,lo:u64,hi:u64,used:u64,overlong:bool,selector:u64) -> u64 {
    if streak < -2 || streak > 2 || used > 16 || (overlong && used != 16) { return 255; }
    let previous = new Tracker {low:20,high:80,streak};
    let line = new LineState {bytes:unpack_line_words(lo,hi),used,overlong,ready:true};
    return view(apply_completed(previous,line),selector);
}
