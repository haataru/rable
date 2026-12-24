mod format;
mod codec;
mod consumer;
use crate::format::Reading;
use crate::consumer::roundtrip;

#[verified]
#[total]
fn wrong(x:u16)->u16
    requires { x == 42 }
    ensures { result == 43 }
{
    return roundtrip(new Reading { value:x,flags:1 }).value;
}
