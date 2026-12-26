mod temperature_tracker;
use crate::temperature_tracker::Tracker;
use crate::temperature_tracker::observe;

// Scalar transport for the test oracle. Unpack into the ordinary Rable record;
// the tracker and event detection are not reimplemented in this probe.
#[verified]
#[total]
fn sample(low:i16, high:i16, streak:i8, reading:i16) -> u64 {
    if low > high || streak < -2 || streak > 2 { return 255; }
    let previous = new Tracker { low, high, streak };
    let event = observe(previous,reading);
    let mut out:u64 = cast::<u64>(event.next.streak + 2);
    if event.opened { out = out + 8; }
    if event.closed { out = out + 16; }
    return out;
}
