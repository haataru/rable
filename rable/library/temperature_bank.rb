use crate::bounded_map::BoundedMap;
use crate::bounded_map::find;
use crate::bounded_map::empty;
use crate::bounded_map::put;
use crate::temperature_tracker::Tracker;
use crate::temperature_tracker::observe;

// All registered sensors share one inclusive calibration band. The map stores
// independent saturated streaks, not samples or an ever-growing counter.
pub struct SensorBank<const N:u64> { low:i16, high:i16, states:BoundedMap<i8,const N> }
pub struct Registration<const N:u64> { state:SensorBank<const N>, status:u8 }
pub struct Reading<const N:u64> { state:SensorBank<const N>, found:bool, opened:bool, closed:bool }

pub const REGISTERED:u8 = 0;
pub const ALREADY_REGISTERED:u8 = 1;
pub const FULL:u8 = 2;

#[verified]
#[total]
pub fn new_bank<const N:u64>(low:i16, high:i16, keys:[u64;N], streaks:[i8;N]) -> SensorBank<const N>
    requires { N <= 8 && low <= high }
    ensures { result.low == low && result.high == high && result.states.used == 0 }
    ensures { forall k:u64 in 0..N {
        result.states.keys[k] == keys[k] && result.states.values[k] == streaks[k]
    } }
{
    let states = empty::<i8,const N>(keys,streaks);
    return new SensorBank<const N>{ low, high, states };
}

// A duplicate registration is deliberately a no-op, not an alarm reset.
#[verified]
#[total]
pub fn register<const N:u64>(s:SensorBank<const N>, key:u64) -> Registration<const N>
    requires { N <= 8 && s.low <= s.high && s.states.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i >= j || j >= s.states.used || s.states.keys[i] != s.states.keys[j]
    } } }
    requires { forall k:u64 in 0..N {
        k >= s.states.used || (-2 <= s.states.values[k] && s.states.values[k] <= 2)
    } }
    ensures { result.state.low == s.low && result.state.high == s.high }
    ensures { (result.status == ALREADY_REGISTERED) ==
        (exists k:u64 in 0..N { k < s.states.used && s.states.keys[k] == key }) }
    ensures { (result.status == FULL) ==
        (s.states.used == N && (forall k:u64 in 0..N { k >= s.states.used || s.states.keys[k] != key })) }
    ensures { (result.status == REGISTERED) == (s.states.used < N &&
        (forall k:u64 in 0..N { k >= s.states.used || s.states.keys[k] != key })) }
    ensures { result.status <= FULL }
    ensures { result.state.states.used <= N }
    ensures { result.status == REGISTERED || result.state.states.used == s.states.used }
    ensures { result.status != REGISTERED || result.state.states.used == s.states.used+1 }
    ensures { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i >= j || j >= result.state.states.used || result.state.states.keys[i] != result.state.states.keys[j]
    } } }
    ensures { forall k:u64 in 0..N {
        k >= result.state.states.used ||
        (-2 <= result.state.states.values[k] && result.state.states.values[k] <= 2)
    } }
    ensures { forall k:u64 in 0..N {
        (result.status == REGISTERED && k == s.states.used) ||
        (result.state.states.keys[k] == s.states.keys[k] && result.state.states.values[k] == s.states.values[k])
    } }
    ensures { result.status != REGISTERED ||
        (result.state.states.keys[s.states.used] == key && result.state.states.values[s.states.used] == 0) }
{
    let pos = find::<i8,const N>(s.states,key);
    if pos < s.states.used {
        return new Registration<const N>{ state:s, status:ALREADY_REGISTERED };
    }
    if s.states.used == N {
        return new Registration<const N>{ state:s, status:FULL };
    }
    let added = put::<i8,const N>(s.states,key,0);
    return new Registration<const N>{
        state:new SensorBank<const N>{low:s.low,high:s.high,states:added.state},
        status:REGISTERED
    };
}

#[verified]
#[total]
pub fn record<const N:u64>(s:SensorBank<const N>, key:u64, reading:i16) -> Reading<const N>
    requires { N <= 8 && s.low <= s.high && s.states.used <= N }
    requires { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i >= j || j >= s.states.used || s.states.keys[i] != s.states.keys[j]
    } } }
    requires { forall k:u64 in 0..N {
        k >= s.states.used || (-2 <= s.states.values[k] && s.states.values[k] <= 2)
    } }
    ensures { result.state.low == s.low && result.state.high == s.high }
    ensures { result.state.states.used == s.states.used }
    ensures { result.found == (exists k:u64 in 0..N { k < s.states.used && s.states.keys[k] == key }) }
    ensures { result.found || (!result.opened && !result.closed) }
    ensures { forall i:u64 in 0..N { forall j:u64 in 0..N {
        i >= j || j >= result.state.states.used || result.state.states.keys[i] != result.state.states.keys[j]
    } } }
    ensures { forall k:u64 in 0..N {
        k >= result.state.states.used ||
        (-2 <= result.state.states.values[k] && result.state.states.values[k] <= 2)
    } }
    ensures { forall k:u64 in 0..N {
        result.state.states.keys[k] == s.states.keys[k] &&
        ((k < s.states.used && s.states.keys[k] == key) || result.state.states.values[k] == s.states.values[k])
    } }
    ensures { forall k:u64 in 0..N {
        k >= s.states.used || s.states.keys[k] != key ||
        ((result.state.states.values[k] == -2) == (reading < s.low && s.states.values[k] < 0))
    } }
    ensures { forall k:u64 in 0..N {
        k >= s.states.used || s.states.keys[k] != key ||
        ((result.state.states.values[k] == -1) == (reading < s.low && s.states.values[k] >= 0))
    } }
    ensures { forall k:u64 in 0..N {
        k >= s.states.used || s.states.keys[k] != key ||
        ((result.state.states.values[k] == 0) == (s.low <= reading && reading <= s.high))
    } }
    ensures { forall k:u64 in 0..N {
        k >= s.states.used || s.states.keys[k] != key ||
        ((result.state.states.values[k] == 1) == (reading > s.high && s.states.values[k] <= 0))
    } }
    ensures { forall k:u64 in 0..N {
        k >= s.states.used || s.states.keys[k] != key ||
        ((result.state.states.values[k] == 2) == (reading > s.high && s.states.values[k] > 0))
    } }
    ensures { forall k:u64 in 0..N {
        k >= s.states.used || s.states.keys[k] != key ||
        (result.opened == ((s.states.values[k] == -1 && reading < s.low) || (s.states.values[k] == 1 && reading > s.high)))
    } }
    ensures { forall k:u64 in 0..N {
        k >= s.states.used || s.states.keys[k] != key ||
        (result.closed == ((s.states.values[k] == -2 && reading >= s.low) || (s.states.values[k] == 2 && reading <= s.high)))
    } }
    ensures { !(result.opened && result.closed) }
{
    let pos = find::<i8,const N>(s.states,key);
    if pos == s.states.used {
        return new Reading<const N>{state:s,found:false,opened:false,closed:false};
    }
    let sensor = new Tracker {low:s.low, high:s.high, streak:s.states.values[pos]};
    let transition = observe(sensor,reading);
    let next = put::<i8,const N>(s.states,key,transition.next.streak);
    return new Reading<const N>{
        state:new SensorBank<const N>{low:s.low,high:s.high,states:next.state},
        found:true,opened:transition.opened,closed:transition.closed
    };
}
