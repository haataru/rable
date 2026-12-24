mod format;
mod codec;
use crate::format::LEN;
use crate::format::ENVELOPE;
use crate::codec::place;

#[verified]
#[total]
fn wrong(dst:[u8;ENVELOPE])->[u8;ENVELOPE]
    requires { dst[8] == 7 }
    ensures { result[8] == 42 }
{
    return place(dst,[1,3,0,42,0,46,0],1);
}
