mod counter;
mod word_counter;
use crate::word_counter::elapsed;

// Three observations of the same full-width hardware tick counter.
#[verified]
#[total]
fn main() -> u64
    ensures { result == 15 }
{
    let first = elapsed::<u64>(18446744073709551610, 4);
    let second = elapsed::<u64>(4, 9);
    assert(first == 10 && second == 5);
    return first + second;
}
