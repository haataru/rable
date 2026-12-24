use crate::outcome::Result;

// Error precedence is shape first, then character syntax. A two-byte
// field is never interpreted as a signed or prefixed number.
pub const EMPTY: u8 = 1;
pub const LENGTH: u8 = 2;
pub const NOT_HEX: u8 = 3;

#[verified]
#[total]
fn nibble(c: u8) -> u8
    ensures { result <= 16 }
    ensures { (result == 16) ==
              ((c < 48 || c > 57) && (c < 65 || c > 70) && (c < 97 || c > 102)) }
    ensures { c < 48 || c > 57 || result == c - 48 }
    ensures { c < 65 || c > 70 || result == c - 55 }
    ensures { c < 97 || c > 102 || result == c - 87 }
{
    if c >= 48 && c <= 57 { return c - 48; }
    if c >= 65 && c <= 70 { return c - 55; }
    if c >= 97 && c <= 102 { return c - 87; }
    return 16;
}

#[verified]
#[total]
pub fn hex_octet(src: &[u8]) -> Result<u8, u8>
    ensures { (is_variant(result, Result::<u8, u8>::Err) &&
               payload(result, Result::<u8, u8>::Err, 0) == EMPTY) == (old(*src).len() == 0) }
    ensures { (is_variant(result, Result::<u8, u8>::Err) &&
               payload(result, Result::<u8, u8>::Err, 0) == LENGTH) ==
               (old(*src).len() > 0 && old(*src).len() != 2) }
    ensures { !is_variant(result, Result::<u8, u8>::Err) ||
               (payload(result, Result::<u8, u8>::Err, 0) >= EMPTY &&
                payload(result, Result::<u8, u8>::Err, 0) <= NOT_HEX) }
    ensures { !is_variant(result, Result::<u8, u8>::Err) ||
               payload(result, Result::<u8, u8>::Err, 0) != NOT_HEX || old(*src).len() == 2 }
    ensures { !is_variant(result, Result::<u8, u8>::Err) ||
               payload(result, Result::<u8, u8>::Err, 0) != NOT_HEX ||
               ((old(*src)[0] < 48 || old(*src)[0] > 57) &&
                (old(*src)[0] < 65 || old(*src)[0] > 70) &&
                (old(*src)[0] < 97 || old(*src)[0] > 102)) ||
               ((old(*src)[1] < 48 || old(*src)[1] > 57) &&
                (old(*src)[1] < 65 || old(*src)[1] > 70) &&
                (old(*src)[1] < 97 || old(*src)[1] > 102)) }
    ensures { old(*src).len() != 2 ||
               !((old(*src)[0] < 48 || old(*src)[0] > 57) &&
                 (old(*src)[0] < 65 || old(*src)[0] > 70) &&
                 (old(*src)[0] < 97 || old(*src)[0] > 102)) ||
               (is_variant(result, Result::<u8, u8>::Err) &&
                payload(result, Result::<u8, u8>::Err, 0) == NOT_HEX) }
    ensures { old(*src).len() != 2 ||
               !((old(*src)[1] < 48 || old(*src)[1] > 57) &&
                 (old(*src)[1] < 65 || old(*src)[1] > 70) &&
                 (old(*src)[1] < 97 || old(*src)[1] > 102)) ||
               (is_variant(result, Result::<u8, u8>::Err) &&
                payload(result, Result::<u8, u8>::Err, 0) == NOT_HEX) }
    ensures { !is_variant(result, Result::<u8, u8>::Ok) || old(*src).len() == 2 }
    ensures { !is_variant(result, Result::<u8, u8>::Ok) || old(*src)[0] < 48 || old(*src)[0] > 57 ||
               old(*src)[1] < 48 || old(*src)[1] > 57 ||
               payload(result, Result::<u8, u8>::Ok, 0) == (old(*src)[0] - 48) * 16 + old(*src)[1] - 48 }
    ensures { !is_variant(result, Result::<u8, u8>::Ok) || old(*src)[0] < 48 || old(*src)[0] > 57 ||
               old(*src)[1] < 65 || old(*src)[1] > 70 ||
               payload(result, Result::<u8, u8>::Ok, 0) == (old(*src)[0] - 48) * 16 + old(*src)[1] - 55 }
    ensures { !is_variant(result, Result::<u8, u8>::Ok) || old(*src)[0] < 48 || old(*src)[0] > 57 ||
               old(*src)[1] < 97 || old(*src)[1] > 102 ||
               payload(result, Result::<u8, u8>::Ok, 0) == (old(*src)[0] - 48) * 16 + old(*src)[1] - 87 }
    ensures { !is_variant(result, Result::<u8, u8>::Ok) || old(*src)[0] < 65 || old(*src)[0] > 70 ||
               old(*src)[1] < 48 || old(*src)[1] > 57 ||
               payload(result, Result::<u8, u8>::Ok, 0) == (old(*src)[0] - 55) * 16 + old(*src)[1] - 48 }
    ensures { !is_variant(result, Result::<u8, u8>::Ok) || old(*src)[0] < 65 || old(*src)[0] > 70 ||
               old(*src)[1] < 65 || old(*src)[1] > 70 ||
               payload(result, Result::<u8, u8>::Ok, 0) == (old(*src)[0] - 55) * 16 + old(*src)[1] - 55 }
    ensures { !is_variant(result, Result::<u8, u8>::Ok) || old(*src)[0] < 65 || old(*src)[0] > 70 ||
               old(*src)[1] < 97 || old(*src)[1] > 102 ||
               payload(result, Result::<u8, u8>::Ok, 0) == (old(*src)[0] - 55) * 16 + old(*src)[1] - 87 }
    ensures { !is_variant(result, Result::<u8, u8>::Ok) || old(*src)[0] < 97 || old(*src)[0] > 102 ||
               old(*src)[1] < 48 || old(*src)[1] > 57 ||
               payload(result, Result::<u8, u8>::Ok, 0) == (old(*src)[0] - 87) * 16 + old(*src)[1] - 48 }
    ensures { !is_variant(result, Result::<u8, u8>::Ok) || old(*src)[0] < 97 || old(*src)[0] > 102 ||
               old(*src)[1] < 65 || old(*src)[1] > 70 ||
               payload(result, Result::<u8, u8>::Ok, 0) == (old(*src)[0] - 87) * 16 + old(*src)[1] - 55 }
    ensures { !is_variant(result, Result::<u8, u8>::Ok) || old(*src)[0] < 97 || old(*src)[0] > 102 ||
               old(*src)[1] < 97 || old(*src)[1] > 102 ||
               payload(result, Result::<u8, u8>::Ok, 0) == (old(*src)[0] - 87) * 16 + old(*src)[1] - 87 }
{
    let n: u64 = (*src).len();
    if n == 0 { return Result::<u8, u8>::Err(EMPTY); }
    if n != 2 { return Result::<u8, u8>::Err(LENGTH); }
    let high: u8 = nibble((*src)[0]);
    let low: u8 = nibble((*src)[1]);
    if high == 16 || low == 16 { return Result::<u8, u8>::Err(NOT_HEX); }
    return Result::<u8, u8>::Ok(high * 16 + low);
}

#[verified]
#[total]
fn digit(value: u8) -> u8
    requires { value < 16 }
    ensures { value >= 10 || result == value + 48 }
    ensures { value < 10 || result == value + 87 }
{
    if value < 10 { return value + 48; }
    return value + 87;
}

// Fixed two-byte lowercase formatting, zero-padded, not NUL-terminated.
#[verified]
#[total]
pub fn format_hex_octet(value: u8) -> [u8; 2]
    ensures { (result[0] >= 48 && result[0] <= 57) || (result[0] >= 97 && result[0] <= 102) }
    ensures { (result[1] >= 48 && result[1] <= 57) || (result[1] >= 97 && result[1] <= 102) }
    ensures { result[0] > 57 || result[1] > 57 || value == (result[0] - 48) * 16 + result[1] - 48 }
    ensures { result[0] > 57 || result[1] < 97 || value == (result[0] - 48) * 16 + result[1] - 87 }
    ensures { result[0] < 97 || result[1] > 57 || value == (result[0] - 87) * 16 + result[1] - 48 }
    ensures { result[0] < 97 || result[1] < 97 || value == (result[0] - 87) * 16 + result[1] - 87 }
{
    let high: u8 = value / 16;
    let low: u8 = value % 16;
    return [digit(high), digit(low)];
}
