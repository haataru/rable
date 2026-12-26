use crate::outcome::Result;

// Signed tenths are ASCII integer tokens, e.g. "-22" means -2.2 degrees.
// Input is an already supplied byte prefix, not an I/O operation.
// Grammar: [+-]?[0-9]{1,5}. Unused array cells are ignored.
pub const MALFORMED:u8 = 1;
pub const OUT_OF_RANGE:u8 = 2;

#[verified]
#[total]
fn magnitude(src:[u8;6], start:u64, count:u64) -> i32
    requires { start <= 1 && count >= 1 && count <= 5 }
    ensures { count != 1 || result == (cast::<i32>(src[start]) - 48) }
    ensures { count != 2 || result == (cast::<i32>(src[start]) - 48) * 10 + (cast::<i32>(src[start+1]) - 48) }
    ensures { count != 3 || result == (cast::<i32>(src[start]) - 48) * 100 + (cast::<i32>(src[start+1]) - 48) * 10 + (cast::<i32>(src[start+2]) - 48) }
    ensures { count != 4 || result == (cast::<i32>(src[start]) - 48) * 1000 + (cast::<i32>(src[start+1]) - 48) * 100 + (cast::<i32>(src[start+2]) - 48) * 10 + (cast::<i32>(src[start+3]) - 48) }
    ensures { count != 5 || result == (cast::<i32>(src[start]) - 48) * 10000 + (cast::<i32>(src[start+1]) - 48) * 1000 + (cast::<i32>(src[start+2]) - 48) * 100 + (cast::<i32>(src[start+3]) - 48) * 10 + (cast::<i32>(src[start+4]) - 48) }
{
    let a:i32 = cast::<i32>(src[start]) - 48;
    if count == 1 { return a; }
    let b:i32 = a*10 + cast::<i32>(src[start+1]) - 48;
    if count == 2 { return b; }
    let c:i32 = b*10 + cast::<i32>(src[start+2]) - 48;
    if count == 3 { return c; }
    let d:i32 = c*10 + cast::<i32>(src[start+3]) - 48;
    if count == 4 { return d; }
    return d*10 + cast::<i32>(src[start+4]) - 48;
}

#[verified]
#[total]
pub fn parse_tenths(src:[u8;6], used:u64) -> Result<i16,u8>
    ensures {
        (is_variant(result,Result::<i16,u8>::Err) &&
         payload(result,Result::<i16,u8>::Err,0) == MALFORMED) ==
        (used == 0 || used > 6 ||
         ((src[0] == 43 || src[0] == 45) && used == 1) ||
         (src[0] != 43 && src[0] != 45 && used == 6) ||
         exists k:u64 in 0..6 {
             k < used &&
             !(k == 0 && (src[0] == 43 || src[0] == 45)) &&
             (src[k] < 48 || src[k] > 57)
         })
    }
    ensures { !is_variant(result,Result::<i16,u8>::Err) ||
        payload(result,Result::<i16,u8>::Err,0) == MALFORMED ||
        payload(result,Result::<i16,u8>::Err,0) == OUT_OF_RANGE }
    ensures { !(used < 5 || ((src[0] == 43 || src[0] == 45) && used < 6)) ||
        !is_variant(result,Result::<i16,u8>::Err) ||
        payload(result,Result::<i16,u8>::Err,0) != OUT_OF_RANGE }
    ensures { !(used == 5 && src[0] != 43 && src[0] != 45 &&
        (!is_variant(result,Result::<i16,u8>::Err) || payload(result,Result::<i16,u8>::Err,0) != MALFORMED)) ||
        (is_variant(result,Result::<i16,u8>::Err) == ((cast::<i32>(src[0]) - 48) * 10000 + (cast::<i32>(src[1]) - 48) * 1000 + (cast::<i32>(src[2]) - 48) * 100 + (cast::<i32>(src[3]) - 48) * 10 + (cast::<i32>(src[4]) - 48) > 32767)) }
    ensures { !(used == 6 && src[0] == 43 &&
        (!is_variant(result,Result::<i16,u8>::Err) || payload(result,Result::<i16,u8>::Err,0) != MALFORMED)) ||
        (is_variant(result,Result::<i16,u8>::Err) == ((cast::<i32>(src[1]) - 48) * 10000 + (cast::<i32>(src[2]) - 48) * 1000 + (cast::<i32>(src[3]) - 48) * 100 + (cast::<i32>(src[4]) - 48) * 10 + (cast::<i32>(src[5]) - 48) > 32767)) }
    ensures { !(used == 6 && src[0] == 45 &&
        (!is_variant(result,Result::<i16,u8>::Err) || payload(result,Result::<i16,u8>::Err,0) != MALFORMED)) ||
        (is_variant(result,Result::<i16,u8>::Err) == ((cast::<i32>(src[1]) - 48) * 10000 + (cast::<i32>(src[2]) - 48) * 1000 + (cast::<i32>(src[3]) - 48) * 100 + (cast::<i32>(src[4]) - 48) * 10 + (cast::<i32>(src[5]) - 48) > 32768)) }
    ensures { used != 1 || !(src[0] != 43 && src[0] != 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[0]) - 48)) }
    ensures { used != 2 || !(src[0] != 43 && src[0] != 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[0]) - 48) * 10 + (cast::<i32>(src[1]) - 48)) }
    ensures { used != 3 || !(src[0] != 43 && src[0] != 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[0]) - 48) * 100 + (cast::<i32>(src[1]) - 48) * 10 + (cast::<i32>(src[2]) - 48)) }
    ensures { used != 4 || !(src[0] != 43 && src[0] != 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[0]) - 48) * 1000 + (cast::<i32>(src[1]) - 48) * 100 + (cast::<i32>(src[2]) - 48) * 10 + (cast::<i32>(src[3]) - 48)) }
    ensures { used != 5 || !(src[0] != 43 && src[0] != 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[0]) - 48) * 10000 + (cast::<i32>(src[1]) - 48) * 1000 + (cast::<i32>(src[2]) - 48) * 100 + (cast::<i32>(src[3]) - 48) * 10 + (cast::<i32>(src[4]) - 48)) }
    ensures { used != 2 || !(src[0] == 43) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[1]) - 48)) }
    ensures { used != 3 || !(src[0] == 43) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[1]) - 48) * 10 + (cast::<i32>(src[2]) - 48)) }
    ensures { used != 4 || !(src[0] == 43) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[1]) - 48) * 100 + (cast::<i32>(src[2]) - 48) * 10 + (cast::<i32>(src[3]) - 48)) }
    ensures { used != 5 || !(src[0] == 43) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[1]) - 48) * 1000 + (cast::<i32>(src[2]) - 48) * 100 + (cast::<i32>(src[3]) - 48) * 10 + (cast::<i32>(src[4]) - 48)) }
    ensures { used != 6 || !(src[0] == 43) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[1]) - 48) * 10000 + (cast::<i32>(src[2]) - 48) * 1000 + (cast::<i32>(src[3]) - 48) * 100 + (cast::<i32>(src[4]) - 48) * 10 + (cast::<i32>(src[5]) - 48)) }
    ensures { used != 2 || !(src[0] == 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == -((cast::<i32>(src[1]) - 48)) }
    ensures { used != 3 || !(src[0] == 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == -((cast::<i32>(src[1]) - 48) * 10 + (cast::<i32>(src[2]) - 48)) }
    ensures { used != 4 || !(src[0] == 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == -((cast::<i32>(src[1]) - 48) * 100 + (cast::<i32>(src[2]) - 48) * 10 + (cast::<i32>(src[3]) - 48)) }
    ensures { used != 5 || !(src[0] == 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == -((cast::<i32>(src[1]) - 48) * 1000 + (cast::<i32>(src[2]) - 48) * 100 + (cast::<i32>(src[3]) - 48) * 10 + (cast::<i32>(src[4]) - 48)) }
    ensures { used != 6 || !(src[0] == 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == -((cast::<i32>(src[1]) - 48) * 10000 + (cast::<i32>(src[2]) - 48) * 1000 + (cast::<i32>(src[3]) - 48) * 100 + (cast::<i32>(src[4]) - 48) * 10 + (cast::<i32>(src[5]) - 48)) }
{
    if used == 0 || used > 6 { return Result::<i16,u8>::Err(MALFORMED); }
    let signed:bool = src[0] == 43 || src[0] == 45;
    let mut start:u64 = 0;
    if signed { start = 1; }
    if used == start || used-start > 5 {
        return Result::<i16,u8>::Err(MALFORMED);
    }
    for i:u64 in start..used
        invariant { forall k:u64 in 0..6 {
            k < start || k >= i || (src[k] >= 48 && src[k] <= 57)
        } }
    {
        if src[i] < 48 || src[i] > 57 { return Result::<i16,u8>::Err(MALFORMED); }
    }
    let count:u64 = used - start;
    let value:i32 = magnitude(src,start,count);
    if src[0] == 45 {
        if value > 32768 { return Result::<i16,u8>::Err(OUT_OF_RANGE); }
        return Result::<i16,u8>::Ok(cast::<i16>(-value));
    }
    if value > 32767 { return Result::<i16,u8>::Err(OUT_OF_RANGE); }
    return Result::<i16,u8>::Ok(cast::<i16>(value));
}
