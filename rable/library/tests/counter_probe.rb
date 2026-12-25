mod counter;
use crate::counter::ticks_since;

#[verified]
#[total]
fn distance(previous: u64, current: u64, last: u64) -> u64 {
    if previous > last || current > last { return 0; }
    return ticks_since(previous, current, last);
}
