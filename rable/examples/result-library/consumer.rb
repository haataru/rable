use crate::stdlib::option::Option as Maybe;
use crate::stdlib::result_types::Result;
use crate::stdlib::result_types::is_ok;
use crate::arithmetic::checked_add_i8;
use crate::arithmetic::checked_add_u16;
use crate::lookup::get;

#[verified]
#[total]
pub fn signed(x: i8, y: i8) -> i16
    ensures { !(-128 <= x + y && x + y <= 127) || result == cast::<i16>(x) + cast::<i16>(y) }
    ensures { x + y <= 127 || result == 1000 }
    ensures { x + y >= -128 || result == -1000 }
{
    let r: Result<i8, bool> = checked_add_i8(x, y);
    match r {
        Result::<i8, bool>::Ok(v) => { return cast::<i16>(v); },
        Result::<i8, bool>::Err(positive) => {
            if positive { return 1000; } else { return -1000; }
        },
    }
}

#[verified]
#[total]
pub fn unsigned(x: u16, y: u16) -> u32
    ensures { x + y > 65535 || result == cast::<u32>(x) + cast::<u32>(y) }
    ensures { x + y <= 65535 || result == 65536 }
{
    let r: Result<u16, bool> = checked_add_u16(x, y);
    match r {
        Result::<u16, bool>::Err(overflow) => { return 65536; },
        Result::<u16, bool>::Ok(v) => { return cast::<u32>(v); },
    }
}

#[verified]
#[total]
pub fn read_or(data: &[i64], i: u64, fallback: i64) -> i64
    ensures { !(i < (*data).len()) || result == old(*data)[i] }
    ensures { i < (*data).len() || result == fallback }
{
    let value: Maybe<i64> = get(data, i);
    match value {
        Maybe::<i64>::Some(v) => { return v; },
        Maybe::<i64>::None => { return fallback; },
    }
}

#[verified]
#[total]
pub fn result_flags() -> bool
    ensures { result }
{
    let ok: Result<u16, bool> = Result::<u16, bool>::Ok(65535);
    let fail: Result<i8, bool> = Result::<i8, bool>::Err(false);
    return is_ok::<u16, bool>(ok) && !is_ok::<i8, bool>(fail);
}
