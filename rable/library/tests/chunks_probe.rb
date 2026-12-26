mod intervals;
mod sizes;
mod chunks;
use crate::intervals::Interval;
use crate::chunks::cover;

#[verified]
#[total]
fn field(a:u64, b:u64, c:u64, d:u64, unit:u64, which:u64) -> u64 {
    if a > b || c > d || unit == 0 { return 0; }
    let domain = new Interval { start:a, stop:b };
    let requested = new Interval { start:c, stop:d };
    let span = cover(domain,requested,unit);
    if which == 0 { return span.covered.start; }
    if which == 1 { return span.covered.stop; }
    if which == 2 { return span.first; }
    if which == 3 { return span.past; }
    return span.count;
}
