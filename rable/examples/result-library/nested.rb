// A genuine nested generic outcome: absence is distinct from an error.
mod stdlib;
use crate::stdlib::option::Option;
use crate::stdlib::result_types::Result;

#[verified]
#[total]
fn make(mode:u8, value:u8, error:u16) -> Result<Option<u8>,u16>
    ensures { is_variant(result, Result::<Option<u8>,u16>::Ok) == (mode < 2) }
    ensures { !is_variant(result, Result::<Option<u8>,u16>::Ok) ||
              is_variant(payload(result, Result::<Option<u8>,u16>::Ok, 0), Option::<u8>::Some) == (mode == 1) }
    ensures { mode != 1 || payload(payload(result, Result::<Option<u8>,u16>::Ok, 0), Option::<u8>::Some, 0) == value }
    ensures { mode < 2 || payload(result, Result::<Option<u8>,u16>::Err, 0) == error }
{
    if mode == 0 { return Result::<Option<u8>,u16>::Ok(Option::<u8>::None); }
    if mode == 1 { return Result::<Option<u8>,u16>::Ok(Option::<u8>::Some(value)); }
    return Result::<Option<u8>,u16>::Err(error);
}

#[verified]
#[total]
fn observe(x:Result<Option<u8>,u16>) -> u64
    ensures { !is_variant(x, Result::<Option<u8>,u16>::Ok) ||
              !is_variant(payload(x, Result::<Option<u8>,u16>::Ok, 0), Option::<u8>::None) || result == 0 }
    ensures { !is_variant(x, Result::<Option<u8>,u16>::Ok) ||
              !is_variant(payload(x, Result::<Option<u8>,u16>::Ok, 0), Option::<u8>::Some) ||
              result == 1 + cast::<u64>(payload(payload(x, Result::<Option<u8>,u16>::Ok, 0), Option::<u8>::Some, 0)) }
    ensures { !is_variant(x, Result::<Option<u8>,u16>::Err) ||
              result == 257 + cast::<u64>(payload(x, Result::<Option<u8>,u16>::Err, 0)) }
{
    match x {
        Result::<Option<u8>,u16>::Ok(inner) => {
            match inner {
                Option::<u8>::None => { return 0; },
                Option::<u8>::Some(value) => { return 1 + cast::<u64>(value); },
            }
        },
        Result::<Option<u8>,u16>::Err(error) => { return 257 + cast::<u64>(error); },
    }
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 18446744073709551615 }
{
    let original:Result<Option<u8>,u16> = make(1,255,65535);
    let mut copy:Result<Option<u8>,u16> = original;
    copy = make(0,255,65535);
    let absent = observe(copy);
    copy = make(2,255,65535);
    let failed = observe(copy);
    // Replacing a copy's outer/inner variants never changes the original.
    if observe(original) == 256 && absent == 0 && failed == 65792 &&
       observe(make(1,0,65535)) == 1 {
        return 18446744073709551615;
    }
    return 0;
}
