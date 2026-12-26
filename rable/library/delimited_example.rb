mod delimited;
use crate::delimited::empty;
use crate::delimited::feed;
use crate::delimited::finish;
use crate::delimited::reset;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    let e = empty::<const 3>([99,99,99],44);
    assert(e.bytes[0] == 0 && e.bytes[1] == 0 && e.bytes[2] == 0);
    let r = feed::<const 3>(feed::<const 3>(e,10),44);
    assert(r.ready && r.used == 1 && r.bytes[0] == 10 && r.bytes[1] == 0);
    let fresh = reset::<const 3>(r);
    let eof = finish::<const 3>(fresh);
    assert(!eof.ready);
    let zero = empty::<const 0>([],0);
    let no_data = finish::<const 0>(zero);
    assert(!no_data.ready);
    let full = feed::<const 0>(zero,7);
    assert(full.used == 0 && full.overlong && !full.ready);
    let event = finish::<const 0>(full);
    assert(event.ready && event.overlong && event.used == 0);
    let blank = feed::<const 0>(reset::<const 0>(event),0);
    assert(blank.ready && !blank.overlong && blank.used == 0);
    return 42;
}
