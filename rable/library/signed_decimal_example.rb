mod signed_decimal;
use crate::signed_decimal::format_i16;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    let low = format_i16(-32768);
    assert(low.used == 6);
    assert(low.bytes[0] == 45 && low.bytes[1] == 51 && low.bytes[2] == 50 &&
           low.bytes[3] == 55 && low.bytes[4] == 54 && low.bytes[5] == 56);
    let zero = format_i16(0);
    assert(zero.used == 1 && zero.bytes[0] == 48 && zero.bytes[1] == 0);
    let sample = format_i16(42);
    assert(sample.used == 2 && sample.bytes[0] == 52 && sample.bytes[1] == 50);
    return 42;
}
