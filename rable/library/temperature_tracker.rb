// State for one sensor and one fixed inclusive calibration band. Signed streak
// is clipped to [-2, 2]: its sign is the side, and magnitude 2 is an alarm.
// No sample counter is needed; carrying this value across batches cannot wrap.
pub struct Tracker { low:i16, high:i16, streak:i8 }
pub struct Transition { next:Tracker, opened:bool, closed:bool }

#[verified]
#[total]
pub fn start(low:i16, high:i16) -> Tracker
    requires { low <= high }
    ensures { result.low == low && result.high == high && result.streak == 0 }
{
    return new Tracker { low, high, streak:0 };
}

#[verified]
#[total]
pub fn observe(s:Tracker, reading:i16) -> Transition
    requires { s.low <= s.high && -2 <= s.streak && s.streak <= 2 }
    ensures { result.next.low == s.low && result.next.high == s.high }
    ensures { -2 <= result.next.streak && result.next.streak <= 2 }
    ensures { (result.next.streak == -2) == (reading < s.low && s.streak < 0) }
    ensures { (result.next.streak == -1) == (reading < s.low && s.streak >= 0) }
    ensures { (result.next.streak == 0) == (s.low <= reading && reading <= s.high) }
    ensures { (result.next.streak == 1) == (reading > s.high && s.streak <= 0) }
    ensures { (result.next.streak == 2) == (reading > s.high && s.streak > 0) }
    ensures { result.opened == ((s.streak == -1 && reading < s.low) ||
                                (s.streak == 1 && reading > s.high)) }
    ensures { result.closed == ((s.streak == -2 && reading >= s.low) ||
                                (s.streak == 2 && reading <= s.high)) }
    ensures { !(result.opened && result.closed) }
{
    let mut streak:i8 = 0;
    if reading < s.low {
        if s.streak < 0 { streak = -2; } else { streak = -1; }
    }
    if reading > s.high {
        if s.streak > 0 { streak = 2; } else { streak = 1; }
    }
    let opened = (streak == -2 || streak == 2) && streak != s.streak;
    let closed = (s.streak == -2 || s.streak == 2) && streak != s.streak;
    return new Transition {
        next:new Tracker { low:s.low, high:s.high, streak }, opened, closed
    };
}
