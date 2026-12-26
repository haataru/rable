use crate::intervals::Interval;
use crate::sizes::round_up;

// Half-open chunk indices in a grid anchored at zero. The clipped interval
// stays in the caller's coordinate system, including for empty spans.
pub struct ChunkSpan { covered:Interval, first:u64, past:u64, count:u64 }

#[verified]
#[total]
pub fn cover(domain:Interval, requested:Interval, unit:u64) -> ChunkSpan
    requires { domain.start <= domain.stop && requested.start <= requested.stop && unit > 0 }
    ensures { old(domain).start <= result.covered.start && result.covered.start <= result.covered.stop &&
              result.covered.stop <= old(domain).stop }
    ensures { old(requested).start > old(domain).start || result.covered.start == old(domain).start }
    ensures { old(requested).start < old(domain).stop || result.covered.start == old(domain).stop }
    ensures { old(requested).start <= old(domain).start || old(requested).start >= old(domain).stop ||
              result.covered.start == old(requested).start }
    ensures { old(requested).stop > old(domain).start || result.covered.stop == old(domain).start }
    ensures { old(requested).stop < old(domain).stop || result.covered.stop == old(domain).stop }
    ensures { old(requested).stop <= old(domain).start || old(requested).stop >= old(domain).stop ||
              result.covered.stop == old(requested).stop }
    ensures { result.covered.start != result.covered.stop || (result.first == 0 && result.past == 0) }
    ensures { result.covered.start == result.covered.stop ||
              (result.first * unit <= result.covered.start && result.covered.start < (result.first + 1) * unit &&
               (result.past - 1) * unit < result.covered.stop && result.covered.stop <= result.past * unit) }
    ensures { result.first + result.count == result.past }
{
    let p = domain.partition(requested);
    let lo = domain.start + p.before;
    let hi = domain.stop - p.after;
    let covered = new Interval { start:lo, stop:hi };
    if lo == hi {
        return new ChunkSpan { covered, first:0, past:0, count:0 };
    }
    let first = lo / unit;
    let past = round_up(hi,unit).units;
    return new ChunkSpan { covered, first, past, count:past - first };
}
