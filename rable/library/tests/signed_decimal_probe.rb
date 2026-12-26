mod signed_decimal;
use crate::signed_decimal::format_i16;
#[verified]
#[total]
fn sample(x:i16, field:u64) -> u64 {
    let value = format_i16(x);
    if field >= 6 { return value.used; }
    return cast::<u64>(value.bytes[field]);
}
