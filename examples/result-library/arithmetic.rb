use crate::stdlib::result_types::Result;

// Err(true) is positive overflow and Err(false) is negative overflow. All
// machine i8 operands, not only already safe sums, are accepted.
#[verified]
#[total]
pub fn checked_add_i8(x: i8, y: i8) -> Result<i8, bool>
    ensures { is_variant(result, Result::<i8, bool>::Ok) == (-128 <= x + y && x + y <= 127) }
    ensures { !is_variant(result, Result::<i8, bool>::Ok) || payload(result, Result::<i8, bool>::Ok, 0) == x + y }
    ensures { !is_variant(result, Result::<i8, bool>::Err) || payload(result, Result::<i8, bool>::Err, 0) == (x + y > 127) }
{
    if y >= 0 {
        if x > 127 - y {
            return Result::<i8, bool>::Err(true);
        }
    } else {
        if x < -128 - y {
            return Result::<i8, bool>::Err(false);
        }
    }
    return Result::<i8, bool>::Ok(x + y);
}

#[verified]
#[total]
pub fn checked_add_u16(x: u16, y: u16) -> Result<u16, bool>
    ensures { is_variant(result, Result::<u16, bool>::Ok) == (x + y <= 65535) }
    ensures { !is_variant(result, Result::<u16, bool>::Ok) || payload(result, Result::<u16, bool>::Ok, 0) == x + y }
    ensures { !is_variant(result, Result::<u16, bool>::Err) || payload(result, Result::<u16, bool>::Err, 0) }
{
    if x > 65535 - y {
        return Result::<u16, bool>::Err(true);
    }
    return Result::<u16, bool>::Ok(x + y);
}
