mod intervals;
mod sizes;
mod chunks;
use crate::intervals::Interval;
use crate::chunks::cover;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    let domain = new Interval { start:16, stop:1000 };
    let request = new Interval { start:0, stop:673 };
    let span = cover(domain,request,16);
    assert(span.covered.start == 16 && span.covered.stop == 673);
    assert(span.first == 1 && span.past == 43);
    return span.count;
}
