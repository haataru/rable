// Shortest forward distance on a counter whose inclusive maximum is last.
// Computing last + 1 would overflow for a full-width u64 counter.
#[verified]
#[total]
pub fn ticks_since(previous: u64, current: u64, last: u64) -> u64
    requires { previous <= last && current <= last }
    ensures { result <= last }
    ensures { previous > current || result == current - previous }
    ensures { previous <= current || result == (last - previous) + current + 1 }
{
    if previous <= current { return current - previous; }
    return (last - previous) + current + 1;
}
