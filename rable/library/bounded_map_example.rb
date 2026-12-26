mod outcome;
mod bounded_map;
use crate::outcome::Option;
use crate::bounded_map::empty;
use crate::bounded_map::put;
use crate::bounded_map::get;
use crate::bounded_map::remove;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    let m = empty::<i16,const 2>([99,99],[-1,-1]);
    let a = put::<i16,const 2>(m,0,-12);
    assert(a.accepted && a.inserted && a.state.used == 1);
    let b = put::<i16,const 2>(a.state,18446744073709551615,7);
    assert(b.accepted && b.inserted && b.state.used == 2);
    let full = put::<i16,const 2>(b.state,1,123);
    assert(!full.accepted && !full.inserted);
    let replaced = put::<i16,const 2>(full.state,0,42);
    assert(replaced.accepted && !replaced.inserted);
    let x = get::<i16,const 2>(replaced.state,0);
    let y = get::<i16,const 2>(replaced.state,18446744073709551615);
    let z = get::<i16,const 2>(replaced.state,1);
    assert(is_variant(x,Option::<i16>::Some) && payload(x,Option::<i16>::Some,0) == 42);
    assert(is_variant(y,Option::<i16>::Some) && payload(y,Option::<i16>::Some,0) == 7);
    assert(is_variant(z,Option::<i16>::None));
    let zero = empty::<u64,const 0>([],[]);
    let denied = put::<u64,const 0>(zero,0,8);
    assert(!denied.accepted && !denied.inserted && denied.state.used == 0);
    assert(is_variant(get::<u64,const 0>(denied.state,0),Option::<u64>::None));
    let r = remove::<i16,const 2>(replaced.state,0,-1);
    assert(r.removed && r.position == 0 && r.previous == 42 && r.state.used == 1);
    let retained = get::<i16,const 2>(r.state,18446744073709551615);
    assert(is_variant(retained,Option::<i16>::Some) && payload(retained,Option::<i16>::Some,0) == 7);
    assert(is_variant(get::<i16,const 2>(r.state,0),Option::<i16>::None));
    let absent = remove::<i16,const 2>(r.state,0,-99);
    assert(!absent.removed && absent.previous == -99 && absent.state.used == 1);
    let wide = empty::<u64,const 1>([0],[0]);
    let wide_put = put::<u64,const 1>(wide,18446744073709551615,18446744073709551615);
    let wide_value = get::<u64,const 1>(wide_put.state,18446744073709551615);
    assert(is_variant(wide_value,Option::<u64>::Some) &&
           payload(wide_value,Option::<u64>::Some,0) == 18446744073709551615);
    let flags = empty::<bool,const 1>([0],[false]);
    let flag = put::<bool,const 1>(flags,1,true);
    let flag_off = put::<bool,const 1>(flag.state,1,false);
    let disabled = get::<bool,const 1>(flag_off.state,1);
    assert(is_variant(disabled,Option::<bool>::Some) && !payload(disabled,Option::<bool>::Some,0));
    return cast::<u64>(payload(x,Option::<i16>::Some,0));
}
