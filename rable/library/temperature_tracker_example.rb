mod temperature_tracker;
use crate::temperature_tracker::start;
use crate::temperature_tracker::observe;

// Two batches: [50, 81], then [92, 100, -1, 0, 20]. Keep the tracker
// between batches. In particular 81 and 92 qualify together.
#[verified]
#[total]
fn main() -> u64
    ensures { result == 2 }
{
    let s = start(20,80);
    let at50 = observe(s,50);
    let at81 = observe(at50.next,81);
    assert(!at81.opened && at81.next.streak == 1);
    let at92 = observe(at81.next,92);
    assert(at92.opened && at92.next.streak == 2);
    let at100 = observe(at92.next,100);
    assert(!at100.opened && !at100.closed);
    let at_low = observe(at100.next,-1);
    assert(at_low.closed && at_low.next.streak == -1);
    let at_zero = observe(at_low.next,0);
    assert(at_zero.opened && at_zero.next.streak == -2);
    let at20 = observe(at_zero.next,20);
    assert(at20.closed && at20.next.streak == 0);
    let mut openings:u64 = 0;
    if at92.opened { openings = openings+1; }
    if at_zero.opened { openings = openings+1; }
    return openings;
}
