mod outcome;
mod bounded_map;
mod temperature_tracker;
mod temperature_bank;
use crate::temperature_bank::new_bank;
use crate::temperature_bank::register;
use crate::temperature_bank::record;
use crate::temperature_bank::REGISTERED;
use crate::temperature_bank::ALREADY_REGISTERED;
use crate::temperature_bank::FULL;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    let s = new_bank::<const 2>(20,80,[99,99],[127,127]);
    let a = register::<const 2>(s,10);
    assert(a.status == REGISTERED);
    let b = register::<const 2>(a.state,11);
    assert(b.status == REGISTERED);
    let c = register::<const 2>(b.state,12);
    assert(c.status == FULL);
    let x = record::<const 2>(c.state,10,81);
    assert(x.found && !x.opened);
    let y = record::<const 2>(x.state,11,0);
    assert(y.found && !y.opened);
    let z = register::<const 2>(y.state,10);
    assert(z.status == ALREADY_REGISTERED);
    let m = record::<const 2>(z.state,12,100);
    assert(!m.found && !m.opened && !m.closed);
    let aa = record::<const 2>(m.state,10,92);
    assert(aa.found && aa.opened && !aa.closed);
    let bb = record::<const 2>(aa.state,11,0);
    assert(bb.found && bb.opened && !bb.closed);
    let cc = record::<const 2>(bb.state,10,80);
    assert(cc.closed && !cc.opened && cc.state.states.values[1] == -2);
    return 42;
}
