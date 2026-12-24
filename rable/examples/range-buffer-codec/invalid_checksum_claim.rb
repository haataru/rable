mod format;
mod codec;
use crate::format::LEN;
use crate::format::Reading;
use crate::format::Result;
use crate::codec::encode;
use crate::codec::decode;

#[verified]
#[total]
fn wrong(x:u16) -> bool
    requires { x == 0 }
    ensures { result }
{
    let mut bytes:[u8;LEN] = encode(new Reading { value:x,flags:0 });
    bytes[5] = 0;
    bytes[6] = 0;
    let parsed:Result<Reading,bool> = decode(&bytes[0..LEN]);
    return is_variant(parsed,Result::<Reading,bool>::Ok);
}
