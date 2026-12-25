use crate::counter::ticks_since;
use crate::intervals::Interval;

// An observation period and the ticks spent in one known active window.
pub struct Activity { elapsed:u64, active:u64, idle:u64 }

#[verified]
#[total]
pub fn account(previous:u64, current:u64, last:u64, start:u64, stop:u64) -> Activity
    requires { previous <= last && current <= last && start <= stop }
    ensures { previous > current || result.elapsed == current - previous }
    ensures { previous <= current || result.elapsed == (last - previous) + current + 1 }
    ensures { result.elapsed <= last }
    ensures { result.active + result.idle == result.elapsed }
    ensures { start < result.elapsed || result.active == 0 }
    ensures { start >= result.elapsed || stop > result.elapsed || result.active == stop - start }
    ensures { start >= result.elapsed || stop <= result.elapsed || result.active == result.elapsed - start }
{
    let elapsed = ticks_since(previous,current,last);
    let domain:Interval = new Interval { start:0, stop:elapsed };
    let p = domain.partition(new Interval { start:start, stop:stop });
    return new Activity { elapsed:elapsed, active:p.inside, idle:elapsed-p.inside };
}
