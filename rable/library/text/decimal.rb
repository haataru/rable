use crate::outcome::Result;

// Parse a decimal octet field: one to three ASCII digits, no whitespace or
// sign. Leading zeroes are accepted. Length errors take priority over syntax,
// and syntax errors take priority over numeric overflow.
pub const EMPTY: u8 = 1;
pub const TOO_LONG: u8 = 2;
pub const NOT_DIGIT: u8 = 3;
pub const OVERFLOW: u8 = 4;

#[verified]
#[total]
pub fn decimal_octet(src: &[u8]) -> Result<u8, u8>
    ensures { (is_variant(result, Result::<u8, u8>::Err) &&
               payload(result, Result::<u8, u8>::Err, 0) == EMPTY) == (old(*src).len() == 0) }
    ensures { (is_variant(result, Result::<u8, u8>::Err) &&
               payload(result, Result::<u8, u8>::Err, 0) == TOO_LONG) == (old(*src).len() > 3) }
    ensures { (is_variant(result, Result::<u8, u8>::Err) &&
               payload(result, Result::<u8, u8>::Err, 0) == NOT_DIGIT) ==
               (old(*src).len() >= 1 && old(*src).len() <= 3 &&
                (old(*src)[0] < 48 || old(*src)[0] > 57 ||
                 (old(*src).len() >= 2 && (old(*src)[1] < 48 || old(*src)[1] > 57)) ||
                 (old(*src).len() == 3 && (old(*src)[2] < 48 || old(*src)[2] > 57)))) }
    ensures { (is_variant(result, Result::<u8, u8>::Err) &&
               payload(result, Result::<u8, u8>::Err, 0) == OVERFLOW) ==
               (old(*src).len() == 3 &&
                old(*src)[0] >= 48 && old(*src)[0] <= 57 &&
                old(*src)[1] >= 48 && old(*src)[1] <= 57 &&
                old(*src)[2] >= 48 && old(*src)[2] <= 57 &&
                (old(*src)[0] - 48) * 100 + (old(*src)[1] - 48) * 10 + old(*src)[2] - 48 > 255) }
    ensures { !is_variant(result, Result::<u8, u8>::Err) ||
               (payload(result, Result::<u8, u8>::Err, 0) >= EMPTY &&
                payload(result, Result::<u8, u8>::Err, 0) <= OVERFLOW) }
    ensures { !is_variant(result, Result::<u8, u8>::Ok) || old(*src).len() != 1 ||
               payload(result, Result::<u8, u8>::Ok, 0) == old(*src)[0] - 48 }
    ensures { !is_variant(result, Result::<u8, u8>::Ok) || old(*src).len() != 2 ||
               payload(result, Result::<u8, u8>::Ok, 0) == (old(*src)[0] - 48) * 10 + old(*src)[1] - 48 }
    ensures { !is_variant(result, Result::<u8, u8>::Ok) || old(*src).len() != 3 ||
               payload(result, Result::<u8, u8>::Ok, 0) ==
               (old(*src)[0] - 48) * 100 + (old(*src)[1] - 48) * 10 + old(*src)[2] - 48 }
{
    let n: u64 = (*src).len();
    if n == 0 { return Result::<u8, u8>::Err(EMPTY); }
    if n > 3 { return Result::<u8, u8>::Err(TOO_LONG); }

    let a: u8 = (*src)[0];
    if a < 48 || a > 57 { return Result::<u8, u8>::Err(NOT_DIGIT); }
    let one: u8 = a - 48;
    if n == 1 { return Result::<u8, u8>::Ok(one); }

    let b: u8 = (*src)[1];
    if b < 48 || b > 57 { return Result::<u8, u8>::Err(NOT_DIGIT); }
    let two: u8 = one * 10 + (b - 48);
    if n == 2 { return Result::<u8, u8>::Ok(two); }

    let c: u8 = (*src)[2];
    if c < 48 || c > 57 { return Result::<u8, u8>::Err(NOT_DIGIT); }
    let three: u16 = cast::<u16>(two) * 10 + cast::<u16>(c - 48);
    if three > 255 { return Result::<u8, u8>::Err(OVERFLOW); }
    return Result::<u8, u8>::Ok(cast::<u8>(three));
}
