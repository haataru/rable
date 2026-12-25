mod counter;
mod intervals;
mod summary;
mod active_ticks;
use crate::active_ticks::account;
use crate::summary::one;
use crate::summary::merge;

// Fixed trace from a simulated worker, with an eight-bit cyclic tick source.
// Each window is relative to the beginning of its observation period.
// Pack the report into an exact 64-bit scalar: active sum, active max,
// active min, sample count (8 bits each), and total elapsed (high 32 bits).
#[verified]
#[total]
fn main() -> u64
    ensures { result == 128916130317 }
{
    let a = account(250,10,255,2,12);
    let b = account(10,18,255,5,20);
    let c = account(18,18,255,0,4);
    let d = account(18,24,255,2,2);
    let first = merge(one(a.active),one(b.active));
    let second = merge(one(c.active),one(d.active));
    let report = merge(first.state,second.state);
    assert(first.accepted && second.accepted && report.accepted);
    assert(report.state.sum == 13 && report.state.minimum == 0 &&
           report.state.maximum == 10 && report.state.count == 4);
    let elapsed = a.elapsed + b.elapsed + c.elapsed + d.elapsed;
    assert(elapsed == 30);
    assert(a.idle + b.idle + c.idle + d.idle == 17);
    return report.state.sum + report.state.maximum * 256 +
           report.state.minimum * 65536 + report.state.count * 16777216 +
           elapsed * 4294967296;
}
