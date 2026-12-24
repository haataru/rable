mod arithmetic;
use crate::arithmetic::saturate;

// Explicit external entry selection determines which function is exported.
#[verified] #[total]
fn signed8(x: i8) -> i8 ensures { result == x } { return x; }
#[verified] #[total]
fn signed16(x: i16) -> i16 ensures { result == x } { return x; }
#[verified] #[total]
fn signed32(x: i32) -> i32 ensures { result == x } { return x; }
#[verified] #[total]
fn signed64(x: i64) -> i64 ensures { result == x } { return x; }

#[verified] #[total]
fn unsigned8(x: u8) -> u8 ensures { result == x } { return x; }
#[verified] #[total]
fn unsigned16(x: u16) -> u16 ensures { result == x } { return x; }
#[verified] #[total]
fn unsigned32(x: u32) -> u32 ensures { result == x } { return x; }
#[verified] #[total]
fn unsigned64(x: u64) -> u64 ensures { result == x } { return x; }

#[verified] #[total]
fn invert(x: bool) -> bool ensures { result == !x } { return !x; }
#[verified] #[total]
fn empty_result(flag: bool) -> () { return; }
#[verified] #[total]
fn constant() -> u64 ensures { result == 18446744073709551615 } {
    return 18446744073709551615;
}

#[verified] #[total]
fn increment(x: u64) -> u64
    ensures { x == 18446744073709551615 || result == x + 1 }
    ensures { x != 18446744073709551615 || result == x }
{
    return saturate(x);
}

// A weighted sum observes every transported argument, including the two stack
// words. Narrow inputs make all arithmetic representable in i64.
#[verified] #[total]
fn eight(a: i8, b: u8, c: i16, d: u16, e: i32, f: u32, g: i16, h: bool) -> i64
    ensures { !h || result == cast::<i64>(a) + cast::<i64>(b) + cast::<i64>(c) + cast::<i64>(d) +
                             cast::<i64>(e) + cast::<i64>(f) + 3 * cast::<i64>(g) + 1 }
    ensures { h || result == cast::<i64>(a) + cast::<i64>(b) + cast::<i64>(c) + cast::<i64>(d) +
                             cast::<i64>(e) + cast::<i64>(f) + 3 * cast::<i64>(g) }
{
    let sum: i64 = cast::<i64>(a) + cast::<i64>(b) + cast::<i64>(c) + cast::<i64>(d) +
                   cast::<i64>(e) + cast::<i64>(f) + 3 * cast::<i64>(g);
    if h { return sum + 1; }
    return sum;
}
