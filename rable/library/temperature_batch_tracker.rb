// Transition of a single sensor over one bounded numerical batch. "first"
// denotes the newly supplied sample that opens an alarm (not its predecessor).
// At a boundary, a streak from the previous accepted batch is preserved.
use crate::temperature_tracker::Tracker;
use crate::temperature_tracker::Transition;
use crate::temperature_tracker::observe;
use crate::outcome::Result;
use crate::temperature_line::Batch;
use crate::temperature_line::LINE_TOO_LONG;
use crate::temperature_line::TOO_MANY_SAMPLES;
use crate::temperature_token::MALFORMED;
use crate::temperature_token::OUT_OF_RANGE;
use crate::line_accumulator::LineState;
use crate::temperature_line_event::decode_completed;

pub struct BatchTransition { next:Tracker, count:u64, opened:bool, first:u64, above:bool }
pub struct RejectedBatch { next:Tracker, error:u8 }

#[verified]
#[total]
fn maybe_observe(s:Tracker, reading:i16, active:bool) -> Transition
    requires { s.low <= s.high && -2 <= s.streak && s.streak <= 2 }
    ensures { result.next.low == s.low && result.next.high == s.high }
    ensures { -2 <= result.next.streak && result.next.streak <= 2 }
    ensures { active || (result.next.streak == s.streak && !result.opened && !result.closed) }
    ensures { !active || ((result.next.streak == -2) == (reading < s.low && s.streak < 0)) }
    ensures { !active || ((result.next.streak == -1) == (reading < s.low && s.streak >= 0)) }
    ensures { !active || ((result.next.streak == 0) == (s.low <= reading && reading <= s.high)) }
    ensures { !active || ((result.next.streak == 1) == (reading > s.high && s.streak <= 0)) }
    ensures { !active || ((result.next.streak == 2) == (reading > s.high && s.streak > 0)) }
    ensures { result.opened == (active && ((s.streak == -1 && reading < s.low) ||
        (s.streak == 1 && reading > s.high))) }
    ensures { result.closed == (active && ((s.streak == -2 && reading >= s.low) ||
        (s.streak == 2 && reading <= s.high))) }
{
    if active { return observe(s,reading); }
    return new Transition {next:s,opened:false,closed:false};
}

#[verified]
#[total]
pub fn apply_batch(s:Tracker, readings:[i16;4], used:u64) -> BatchTransition
    requires { s.low <= s.high && -2 <= s.streak && s.streak <= 2 && used <= 4 }
    ensures { result.next.low == s.low && result.next.high == s.high && result.count == used }
    ensures { -2 <= result.next.streak && result.next.streak <= 2 }
    ensures { result.first <= used && result.opened == (result.first < used) }
    ensures { result.opened || !result.above }
    ensures { !result.opened || result.above == (readings[result.first] > s.high) }
    ensures { used != 0 || result.next.streak == s.streak }
    ensures { used != 1 || ((result.next.streak == -2) == (readings[0] < s.low && s.streak < 0)) }
    ensures { used != 1 || ((result.next.streak == -1) == (readings[0] < s.low && s.streak >= 0)) }
    ensures { used != 1 || ((result.next.streak == 0) == (s.low <= readings[0] && readings[0] <= s.high)) }
    ensures { used != 1 || ((result.next.streak == 1) == (readings[0] > s.high && s.streak <= 0)) }
    ensures { used != 1 || ((result.next.streak == 2) == (readings[0] > s.high && s.streak > 0)) }
    ensures { used < 2 || ((result.next.streak == -2) == (readings[used-1] < s.low && readings[used-2] < s.low)) }
    ensures { used < 2 || ((result.next.streak == -1) == (readings[used-1] < s.low && readings[used-2] >= s.low)) }
    ensures { used < 2 || ((result.next.streak == 0) == (s.low <= readings[used-1] && readings[used-1] <= s.high)) }
    ensures { used < 2 || ((result.next.streak == 1) == (readings[used-1] > s.high && readings[used-2] <= s.high)) }
    ensures { used < 2 || ((result.next.streak == 2) == (readings[used-1] > s.high && readings[used-2] > s.high)) }
    ensures { used <= 0 || !((s.streak == -1 && readings[0] < s.low) || (s.streak == 1 && readings[0] > s.high)) || result.first <= 0 }
    ensures { !result.opened || result.first != 0 || ((s.streak == -1 && readings[0] < s.low) || (s.streak == 1 && readings[0] > s.high)) }
    ensures { used <= 1 || !((s.streak >= 0 && readings[0] < s.low && readings[1] < s.low) || (s.streak <= 0 && readings[0] > s.high && readings[1] > s.high)) || result.first <= 1 }
    ensures { !result.opened || result.first != 1 || ((s.streak >= 0 && readings[0] < s.low && readings[1] < s.low) || (s.streak <= 0 && readings[0] > s.high && readings[1] > s.high)) }
    ensures { used <= 2 || !((readings[0] >= s.low && readings[1] < s.low && readings[2] < s.low) || (readings[0] <= s.high && readings[1] > s.high && readings[2] > s.high)) || result.first <= 2 }
    ensures { !result.opened || result.first != 2 || ((readings[0] >= s.low && readings[1] < s.low && readings[2] < s.low) || (readings[0] <= s.high && readings[1] > s.high && readings[2] > s.high)) }
    ensures { used <= 3 || !((readings[1] >= s.low && readings[2] < s.low && readings[3] < s.low) || (readings[1] <= s.high && readings[2] > s.high && readings[3] > s.high)) || result.first <= 3 }
    ensures { !result.opened || result.first != 3 || ((readings[1] >= s.low && readings[2] < s.low && readings[3] < s.low) || (readings[1] <= s.high && readings[2] > s.high && readings[3] > s.high)) }
{
    let a = maybe_observe(s,readings[0],used>0);
    let b = maybe_observe(a.next,readings[1],used>1);
    let c = maybe_observe(b.next,readings[2],used>2);
    let d = maybe_observe(c.next,readings[3],used>3);
    if a.opened { return new BatchTransition {next:d.next,count:used,opened:true,first:0,above:readings[0]>s.high}; }
    if b.opened { return new BatchTransition {next:d.next,count:used,opened:true,first:1,above:readings[1]>s.high}; }
    if c.opened { return new BatchTransition {next:d.next,count:used,opened:true,first:2,above:readings[2]>s.high}; }
    if d.opened { return new BatchTransition {next:d.next,count:used,opened:true,first:3,above:readings[3]>s.high}; }
    return new BatchTransition {next:d.next,count:used,opened:false,first:used,above:false};
}

#[verified]
#[total]
pub fn apply_decoded(s:Tracker, decoded:Result<Batch,u8>) -> Result<BatchTransition,RejectedBatch>
    requires { s.low <= s.high && -2 <= s.streak && s.streak <= 2 }
    requires { !is_variant(decoded,Result::<Batch,u8>::Ok) || payload(decoded,Result::<Batch,u8>::Ok,0).used <= 4 }
    requires { !is_variant(decoded,Result::<Batch,u8>::Err) ||
        payload(decoded,Result::<Batch,u8>::Err,0) == MALFORMED ||
        payload(decoded,Result::<Batch,u8>::Err,0) == OUT_OF_RANGE ||
        payload(decoded,Result::<Batch,u8>::Err,0) == TOO_MANY_SAMPLES ||
        payload(decoded,Result::<Batch,u8>::Err,0) == LINE_TOO_LONG }
    ensures { is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ==
        is_variant(decoded,Result::<Batch,u8>::Ok) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Err) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Err,0).next.low == s.low &&
        payload(result,Result::<BatchTransition,RejectedBatch>::Err,0).next.high == s.high &&
        payload(result,Result::<BatchTransition,RejectedBatch>::Err,0).next.streak == s.streak }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Err) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Err,0).error == payload(decoded,Result::<Batch,u8>::Err,0) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.low == s.low &&
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.high == s.high }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        -2 <= payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak &&
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak <= 2 }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count == payload(decoded,Result::<Batch,u8>::Ok,0).used }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first <= payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).opened ==
        (payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first < payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).opened ||
        !payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).above }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        !payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).opened ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).above == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first] > s.high) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 0 ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == s.streak }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 1 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == -2) == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] < s.low &&
        s.streak < 0)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 1 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == -1) == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] < s.low &&
        s.streak >= 0)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 1 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == 0) == (s.low <= payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] <= s.high)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 1 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == 1) == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] > s.high &&
        s.streak <= 0)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 1 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == 2) == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] > s.high &&
        s.streak > 0)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 2 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == -2) == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] < s.low &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] < s.low)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 2 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == -1) == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] < s.low &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] >= s.low)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 2 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == 0) == (s.low <= payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] <= s.high)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 2 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == 1) == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] > s.high &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] <= s.high)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 2 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == 2) == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] > s.high &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] > s.high)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 3 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == -2) == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] < s.low &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] < s.low)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 3 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == -1) == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] < s.low &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] >= s.low)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 3 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == 0) == (s.low <= payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] <= s.high)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 3 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == 1) == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] > s.high &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] <= s.high)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 3 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == 2) == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] > s.high &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] > s.high)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 4 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == -2) == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[3] < s.low &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] < s.low)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 4 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == -1) == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[3] < s.low &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] >= s.low)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 4 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == 0) == (s.low <= payload(decoded,Result::<Batch,u8>::Ok,0).readings[3] &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[3] <= s.high)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 4 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == 1) == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[3] > s.high &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] <= s.high)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count != 4 ||
        ((payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak == 2) == (payload(decoded,Result::<Batch,u8>::Ok,0).readings[3] > s.high &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] > s.high)) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count <= 0 ||
        !(s.streak == -1 &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] < s.low) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first <= 0 }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count <= 0 ||
        !(s.streak == 1 &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] > s.high) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first <= 0 }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        !payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).opened ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first != 0 ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).above ||
        (s.streak == -1 &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] < s.low) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        !payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).opened ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first != 0 ||
        !payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).above ||
        (s.streak == 1 &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] > s.high) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count <= 1 ||
        !(s.streak >= 0 &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] < s.low &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] < s.low) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first <= 1 }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count <= 1 ||
        !(s.streak <= 0 &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] > s.high &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] > s.high) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first <= 1 }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        !payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).opened ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first != 1 ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).above ||
        (s.streak >= 0 &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] < s.low &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] < s.low) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        !payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).opened ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first != 1 ||
        !payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).above ||
        (s.streak <= 0 &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] > s.high &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] > s.high) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count <= 2 ||
        !(payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] >= s.low &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] < s.low &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] < s.low) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first <= 2 }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count <= 2 ||
        !(payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] <= s.high &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] > s.high &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] > s.high) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first <= 2 }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        !payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).opened ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first != 2 ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).above ||
        (payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] >= s.low &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] < s.low &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] < s.low) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        !payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).opened ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first != 2 ||
        !payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).above ||
        (payload(decoded,Result::<Batch,u8>::Ok,0).readings[0] <= s.high &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] > s.high &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] > s.high) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count <= 3 ||
        !(payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] >= s.low &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] < s.low &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[3] < s.low) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first <= 3 }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count <= 3 ||
        !(payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] <= s.high &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] > s.high &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[3] > s.high) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first <= 3 }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        !payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).opened ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first != 3 ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).above ||
        (payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] >= s.low &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] < s.low &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[3] < s.low) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        !payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).opened ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first != 3 ||
        !payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).above ||
        (payload(decoded,Result::<Batch,u8>::Ok,0).readings[1] <= s.high &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[2] > s.high &&
        payload(decoded,Result::<Batch,u8>::Ok,0).readings[3] > s.high) }
{
    match decoded {
        Result::<Batch,u8>::Ok(batch) => { return Result::<BatchTransition,RejectedBatch>::Ok(apply_batch(s,batch.readings,batch.used)); },
        Result::<Batch,u8>::Err(error) => { return Result::<BatchTransition,RejectedBatch>::Err(new RejectedBatch {next:s,error}); },
    }
}

// Decode the complete line before applying anything. Any typed decode error
// returns the supplied original state, so even a late invalid token cannot
// commit only the earlier valid readings.
#[verified]
#[total]
pub fn apply_completed(s:Tracker, line:LineState) -> Result<BatchTransition,RejectedBatch>
    requires { s.low <= s.high && -2 <= s.streak && s.streak <= 2 }
    requires { line.ready && line.used <= 16 && (!line.overlong || line.used == 16) }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Err) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Err,0).next.low == s.low &&
        payload(result,Result::<BatchTransition,RejectedBatch>::Err,0).next.high == s.high &&
        payload(result,Result::<BatchTransition,RejectedBatch>::Err,0).next.streak == s.streak }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Err) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Err,0).error == MALFORMED ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Err,0).error == OUT_OF_RANGE ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Err,0).error == TOO_MANY_SAMPLES ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Err,0).error == LINE_TOO_LONG }
    ensures { (is_variant(result,Result::<BatchTransition,RejectedBatch>::Err) &&
        payload(result,Result::<BatchTransition,RejectedBatch>::Err,0).error == LINE_TOO_LONG) == line.overlong }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.low == s.low &&
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.high == s.high }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        -2 <= payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak &&
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).next.streak <= 2 }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count <= 4 &&
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first <= payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count }
    ensures { !is_variant(result,Result::<BatchTransition,RejectedBatch>::Ok) ||
        payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).opened ==
        (payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).first < payload(result,Result::<BatchTransition,RejectedBatch>::Ok,0).count) }
{
    let decoded = decode_completed(line);
    return apply_decoded(s,decoded);
}
