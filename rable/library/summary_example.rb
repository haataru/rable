mod summary;
use crate::summary::empty;
use crate::summary::one;
use crate::summary::merge;

// Two disjoint batches of measured durations, without storing the samples.
#[verified]
#[total]
fn main() -> u64
    ensures { result == 39 }
{
    let start = empty();
    let a = merge(start, one(8));
    let b = merge(a.state, one(1));
    let c = merge(one(22), one(8));
    let d = merge(b.state, c.state);
    assert(d.accepted && d.state.count == 4 && d.state.minimum == 1 && d.state.maximum == 22);
    return d.state.sum;
}
