mod format;
mod codec;
use crate::format::Reading;
use crate::format::Result;
use crate::codec::decode;

#[verified]
#[total]
fn wrong(x:u8)->bool
    requires { x == 1 }
    ensures { result }
{
    let bytes:[u8;1] = [x];
    let parsed:Result<Reading,bool> = decode(&bytes[0..1]);
    return is_variant(parsed,Result::<Reading,bool>::Ok);
}
