mod format;
mod codec;
mod consumer;
use crate::format::Reading;
use crate::consumer::observed;
use crate::consumer::invalid_examples;

#[verified]
#[total]
fn exercise(value:u16, flags:u8) -> u64
    ensures { flags <= 7 || result == 18446744073709551615 }
    ensures { flags > 7 || result <= 72057594037927935 }
{
    if flags > 7 { return 18446744073709551615; }
    assert(invalid_examples());
    return observed(new Reading { value:value,flags:flags });
}

#[verified]
#[total]
fn main() -> u64
    ensures { result <= 72057594037927935 }
{
    return exercise(4660,5);
}
