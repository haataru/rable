mod line_accumulator;
use crate::line_accumulator::empty_line;
use crate::line_accumulator::feed;
use crate::line_accumulator::finish;
#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    let e = finish(empty_line());
    assert(!e.ready);
    let blank = feed(empty_line(),10);
    assert(blank.ready && blank.used == 0 && !blank.overlong);
    let a = feed(empty_line(),52);
    let b = feed(a,50);
    let c = feed(b,10);
    assert(c.ready && c.used == 2 && !c.overlong &&
           c.bytes[0] == 52 && c.bytes[1] == 50 && c.bytes[2] == 0);
    let d = finish(feed(empty_line(),55));
    assert(d.ready && d.used == 1 && d.bytes[0] == 55 && d.bytes[1] == 0);
    return 42;
}
