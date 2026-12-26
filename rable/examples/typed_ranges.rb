/* Typed iteration does not convert values to a common loop counter. */
#[verified]
#[total]
fn steps_i8(lo:i8, hi:i8) -> i8
    requires { hi <= lo || hi - lo <= 3 }
    ensures { lo >= hi || result == hi - lo }
    ensures { lo < hi || result == 0 }
{
    let mut n:i8 = 0;
    for i:i8 in lo..hi
        invariant { n == i - lo }
        invariant { n <= 3 }
    {
        n = n + 1;
    }
    return n;
}

#[verified]
#[total]
fn steps_i16(lo:i16, hi:i16) -> i16
    requires { hi <= lo || hi - lo <= 3 }
    ensures { lo >= hi || result == hi - lo }
    ensures { lo < hi || result == 0 }
{
    let mut n:i16 = 0;
    for i:i16 in lo..hi
        invariant { n == i - lo }
        invariant { n <= 3 }
    {
        n = n + 1;
    }
    return n;
}

#[verified]
#[total]
fn steps_i32(lo:i32, hi:i32) -> i32
    requires { hi <= lo || hi - lo <= 3 }
    ensures { lo >= hi || result == hi - lo }
    ensures { lo < hi || result == 0 }
{
    let mut n:i32 = 0;
    for i:i32 in lo..hi
        invariant { n == i - lo }
        invariant { n <= 3 }
    {
        n = n + 1;
    }
    return n;
}

#[verified]
#[total]
fn steps_i64(lo:i64, hi:i64) -> i64
    requires { hi <= lo || hi - lo <= 3 }
    ensures { lo >= hi || result == hi - lo }
    ensures { lo < hi || result == 0 }
{
    let mut n:i64 = 0;
    for i:i64 in lo..hi
        invariant { n == i - lo }
        invariant { n <= 3 }
    {
        n = n + 1;
    }
    return n;
}

#[verified]
#[total]
fn steps_u8(lo:u8, hi:u8) -> u8
    requires { hi <= lo || hi - lo <= 3 }
    ensures { lo >= hi || result == hi - lo }
    ensures { lo < hi || result == 0 }
{
    let mut n:u8 = 0;
    for i:u8 in lo..hi
        invariant { n == i - lo }
        invariant { n <= 3 }
    {
        n = n + 1;
    }
    return n;
}

#[verified]
#[total]
fn steps_u16(lo:u16, hi:u16) -> u16
    requires { hi <= lo || hi - lo <= 3 }
    ensures { lo >= hi || result == hi - lo }
    ensures { lo < hi || result == 0 }
{
    let mut n:u16 = 0;
    for i:u16 in lo..hi
        invariant { n == i - lo }
        invariant { n <= 3 }
    {
        n = n + 1;
    }
    return n;
}

#[verified]
#[total]
fn steps_u32(lo:u32, hi:u32) -> u32
    requires { hi <= lo || hi - lo <= 3 }
    ensures { lo >= hi || result == hi - lo }
    ensures { lo < hi || result == 0 }
{
    let mut n:u32 = 0;
    for i:u32 in lo..hi
        invariant { n == i - lo }
        invariant { n <= 3 }
    {
        n = n + 1;
    }
    return n;
}

#[verified]
#[total]
fn steps_u64(lo:u64, hi:u64) -> u64
    requires { hi <= lo || hi - lo <= 3 }
    ensures { lo >= hi || result == hi - lo }
    ensures { lo < hi || result == 0 }
{
    let mut n:u64 = 0;
    for i:u64 in lo..hi
        invariant { n == i - lo }
        invariant { n <= 3 }
    {
        n = n + 1;
    }
    return n;
}

// The generated ranking expression can exceed i64::MAX at loop entry.
// It is mathematical, never a machine-width signed subtraction.
#[verified]
#[total]
fn wide_signed_step() -> i64
    ensures { result == -9223372036854775807 }
{
    let low:i64 = -9223372036854775808;
    let high:i64 = 9223372036854775807;
    let mut value:i64 = low;
    for i:i64 in low..high
        invariant { i <= low + 1 }
        invariant { value == low }
    {
        if i == low { continue; }
        value = i;
        break;
    }
    return value;
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    let observed1 = steps_i8(125,127);
    assert(observed1 == 2);
    let observed2 = steps_i8(127,125);
    assert(observed2 == 0);
    let observed3 = steps_i8(127,127);
    assert(observed3 == 0);
    let observed4 = steps_i8(-1,2);
    assert(observed4 == 3);
    let observed5 = steps_i16(32765,32767);
    assert(observed5 == 2);
    let observed6 = steps_i16(32767,32765);
    assert(observed6 == 0);
    let observed7 = steps_i16(32767,32767);
    assert(observed7 == 0);
    let observed8 = steps_i16(-1,2);
    assert(observed8 == 3);
    let observed9 = steps_i32(2147483645,2147483647);
    assert(observed9 == 2);
    let observed10 = steps_i32(2147483647,2147483645);
    assert(observed10 == 0);
    let observed11 = steps_i32(2147483647,2147483647);
    assert(observed11 == 0);
    let observed12 = steps_i32(-1,2);
    assert(observed12 == 3);
    let observed13 = steps_i64(9223372036854775805,9223372036854775807);
    assert(observed13 == 2);
    let observed14 = steps_i64(9223372036854775807,9223372036854775805);
    assert(observed14 == 0);
    let observed15 = steps_i64(9223372036854775807,9223372036854775807);
    assert(observed15 == 0);
    let observed16 = steps_i64(-1,2);
    assert(observed16 == 3);
    let observed17 = steps_u8(253,255);
    assert(observed17 == 2);
    let observed18 = steps_u8(255,253);
    assert(observed18 == 0);
    let observed19 = steps_u8(255,255);
    assert(observed19 == 0);
    let observed20 = steps_u8(0,3);
    assert(observed20 == 3);
    let observed21 = steps_u16(65533,65535);
    assert(observed21 == 2);
    let observed22 = steps_u16(65535,65533);
    assert(observed22 == 0);
    let observed23 = steps_u16(65535,65535);
    assert(observed23 == 0);
    let observed24 = steps_u16(0,3);
    assert(observed24 == 3);
    let observed25 = steps_u32(4294967293,4294967295);
    assert(observed25 == 2);
    let observed26 = steps_u32(4294967295,4294967293);
    assert(observed26 == 0);
    let observed27 = steps_u32(4294967295,4294967295);
    assert(observed27 == 0);
    let observed28 = steps_u32(0,3);
    assert(observed28 == 3);
    let observed29 = steps_u64(18446744073709551613,18446744073709551615);
    assert(observed29 == 2);
    let observed30 = steps_u64(18446744073709551615,18446744073709551613);
    assert(observed30 == 0);
    let observed31 = steps_u64(18446744073709551615,18446744073709551615);
    assert(observed31 == 0);
    let observed32 = steps_u64(0,3);
    assert(observed32 == 3);
    let observed33 = wide_signed_step();
    assert(observed33 == -9223372036854775807);
    let count0:u64 = cast::<u64>(observed1) + cast::<u64>(observed2) + cast::<u64>(observed3) + cast::<u64>(observed4);
    let count1:u64 = cast::<u64>(observed5) + cast::<u64>(observed6) + cast::<u64>(observed7) + cast::<u64>(observed8);
    let count2:u64 = cast::<u64>(observed9) + cast::<u64>(observed10) + cast::<u64>(observed11) + cast::<u64>(observed12);
    let count3:u64 = cast::<u64>(observed13) + cast::<u64>(observed14) + cast::<u64>(observed15) + cast::<u64>(observed16);
    let count4:u64 = cast::<u64>(observed17) + cast::<u64>(observed18) + cast::<u64>(observed19) + cast::<u64>(observed20);
    let count5:u64 = cast::<u64>(observed21) + cast::<u64>(observed22) + cast::<u64>(observed23) + cast::<u64>(observed24);
    let count6:u64 = cast::<u64>(observed25) + cast::<u64>(observed26) + cast::<u64>(observed27) + cast::<u64>(observed28);
    let count7:u64 = cast::<u64>(observed29) + cast::<u64>(observed30) + cast::<u64>(observed31) + cast::<u64>(observed32);
    let total:u64 = count0 + count1 + count2 + count3 + count4 + count5 + count6 + count7;
    if observed33 == -9223372036854775807 { return total + 2; }
    return total;
}


#[verified]
#[total]
fn count_i8(lo:i8, hi:i8) -> i16
    ensures { hi <= lo || result == cast::<i16>(hi) - cast::<i16>(lo) }
    ensures { hi > lo || result == 0 }
{
    let mut n:i16 = 0;
    for i:i8 in lo..hi invariant { n == cast::<i16>(i) - cast::<i16>(lo) } {
        n = n + 1;
    }
    return n;
}
