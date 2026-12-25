mod counter;
use crate::counter::ticks_since;

// Three observations of the same full-width hardware tick counter.
#[verified]
#[total]
fn main() -> u64
    ensures { result == 15 }
{
    let last: u64 = 18446744073709551615;
    let first = ticks_since(18446744073709551610, 4, last);
    let second = ticks_since(4, 9, last);
    assert(first == 10 && second == 5);
    return first + second;
}
