mod format;
mod codec;
use crate::format::LEN;
use crate::format::ENVELOPE;
use crate::codec::place;

#[verified]
#[total]
fn main() -> u16
    ensures { result == 42 }
{
    let dst:[u8;ENVELOPE] = [10,11,12,13,14,15,16,17,18];
    let bytes:[u8;LEN] = [1,3,0,42,0,46,0];
    let prefix:[u8;ENVELOPE] = place(dst,bytes,0);
    let suffix:[u8;ENVELOPE] = place(dst,bytes,2);
    assert(prefix[7] == 17 && prefix[8] == 18);
    assert(suffix[0] == 10 && suffix[1] == 11);
    assert(prefix[3] == suffix[5]);
    return cast::<u16>(suffix[5]);
}
