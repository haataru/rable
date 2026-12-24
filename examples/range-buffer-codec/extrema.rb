mod format;
mod codec;
mod consumer;
use crate::format::Reading;
use crate::consumer::observed;

#[verified]
#[total]
fn main() -> u64
    ensures { result <= 72057594037927935 }
{
    return observed(new Reading { value:65535,flags:7 });
}
