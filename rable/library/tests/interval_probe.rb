mod intervals;
use crate::intervals::Interval;
use crate::intervals::partition;

// Test adapter for the scalar ABI; malformed inputs are not sent to partition.
#[verified]
#[total]
fn width(a:u64, b:u64, c:u64, d:u64, which:u64) -> u64 {
    if a > b || c > d { return 0; }
    let counts = partition(new Interval { start:a, stop:b }, new Interval { start:c, stop:d });
    if which == 0 { return counts.before; }
    if which == 1 { return counts.inside; }
    return counts.after;
}
