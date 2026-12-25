mod intervals;
use crate::intervals::Interval;
use crate::intervals::partition;

// Of 100 observed elapsed ticks, 78 were inside the requested window.
#[verified]
#[total]
fn main() -> u64
    ensures { result == 78 }
{
    let period = new Interval { start: 18446744073709551515, stop: 18446744073709551615 };
    let active = new Interval { start: 18446744073709551537, stop: 18446744073709551615 };
    let counts = partition(period, active);
    assert(counts.before == 22 && counts.after == 0);
    return counts.inside;
}
