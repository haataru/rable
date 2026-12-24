mod page;
mod readback;

use crate::page::prepare;
use crate::readback::check;

#[verified]
#[total]
fn main() -> i64
    ensures { result == 42 }
{
    // Edge words represent neighboring pages: only the selected logical
    // interval may change, even though its backing object is larger.
    let mut backing: [u16; 8] = [10, 11, 12, 13, 14, 15, 16, 17];
    let mut start: u64 = 1;
    let mut end: u64 = start + 4;
    if true {
        let view: &mut [u16] = &mut backing[start..end];
        // Mutating the endpoint locals after borrowing cannot retarget view.
        start = 0;
        end = 8;
        prepare(view, 4242, 65535);
    }
    assert(backing[0] == 10 && backing[5] == 15 && backing[6] == 16 && backing[7] == 17);
    let valid: bool = check(&backing[1..5], 4242, 65535);
    let wrong_marker: bool = check(&backing[1..5], 0, 65535);
    if valid && !wrong_marker {
        return 42;
    }
    return 0;
}
