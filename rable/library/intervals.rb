// Half-open intervals of u64 positions, e.g. byte offsets or clock ticks.
pub struct Interval { start: u64, stop: u64 }
pub struct Partition { before: u64, inside: u64, after: u64 }

#[verified]
#[total]
fn clip(origin: u64, limit: u64, point: u64) -> u64
    requires { origin <= limit }
    ensures { origin <= result && result <= limit }
    ensures { point >= origin || result == origin }
    ensures { point <= limit || result == limit }
    ensures { point < origin || point > limit || result == point }
{
    if point < origin { return origin; }
    if point > limit { return limit; }
    return point;
}

// Classify each tick of domain by its position relative to window. For
// an empty window at t, the prefix stops at t; no tick belongs to inside.
#[verified]
#[total]
pub fn partition(domain: Interval, window: Interval) -> Partition
    requires { domain.start <= domain.stop && window.start <= window.stop }
    ensures { result.before + result.inside + result.after == old(domain).stop - old(domain).start }
    ensures { old(window).start > old(domain).start || result.before == 0 }
    ensures { old(window).start < old(domain).stop || result.before == old(domain).stop - old(domain).start }
    ensures { old(window).start <= old(domain).start || old(window).start >= old(domain).stop ||
              result.before == old(window).start - old(domain).start }
    ensures { old(window).stop < old(domain).stop || result.after == 0 }
    ensures { old(window).stop > old(domain).start || result.after == old(domain).stop - old(domain).start }
    ensures { old(window).stop <= old(domain).start || old(window).stop >= old(domain).stop ||
              result.after == old(domain).stop - old(window).stop }
    ensures { (result.inside > 0) == (old(domain).start < old(domain).stop && old(window).start < old(window).stop &&
              old(domain).start < old(window).stop && old(window).start < old(domain).stop) }
{
    let first = clip(domain.start, domain.stop, window.start);
    let last = clip(domain.start, domain.stop, window.stop);
    return new Partition { before: first - domain.start, inside: last - first, after: domain.stop - last };
}

impl Interval {
    #[verified]
    #[total]
    pub fn partition(self: Interval, window: Interval) -> Partition
        requires { self.start <= self.stop && window.start <= window.stop }
        ensures { result.before + result.inside + result.after == old(self).stop - old(self).start }
        ensures { old(window).start > old(self).start || result.before == 0 }
        ensures { old(window).start < old(self).stop || result.before == old(self).stop - old(self).start }
        ensures { old(window).start <= old(self).start || old(window).start >= old(self).stop ||
                  result.before == old(window).start - old(self).start }
        ensures { old(window).stop < old(self).stop || result.after == 0 }
        ensures { old(window).stop > old(self).start || result.after == old(self).stop - old(self).start }
        ensures { old(window).stop <= old(self).start || old(window).stop >= old(self).stop ||
                  result.after == old(self).stop - old(window).stop }
        ensures { (result.inside > 0) == (old(self).start < old(self).stop && old(window).start < old(window).stop &&
                  old(self).start < old(window).stop && old(window).start < old(self).stop) }
    {
        return partition(self, window);
    }
}
