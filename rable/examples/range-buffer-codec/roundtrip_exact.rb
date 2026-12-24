mod format;
mod codec;
mod consumer;
use crate::format::Reading;
use crate::consumer::roundtrip;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 16776967 }
{
    let r:Reading = roundtrip(new Reading { value:65535,flags:7 });
    return cast::<u64>(r.value)*256 + cast::<u64>(r.flags);
}
