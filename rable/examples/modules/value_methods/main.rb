mod left;
mod right;
use crate::left::Point as Left;
use crate::right::Point as Right;

#[verified]
fn main() -> i64 ensures { result == 12 } {
    let l:Left = new Left { x:4 };
    let r:Right = new Right { x:7 };
    return l.get() + r.get();
}
