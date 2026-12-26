// Temperatures are in tenths of a degree. Preserve the signed rounding error:
// the exact destination reading is tenths + remainder / scale_denominator.
// Widen before conversion: every i16 input is valid, including -32768.
pub struct Converted { tenths:i32, remainder:i32 }

#[verified]
#[total]
pub fn celsius_to_fahrenheit(c:i16) -> Converted
    ensures { 5 * result.tenths + result.remainder == 9 * cast::<i32>(c) + 1600 }
    ensures { -2 <= result.remainder && result.remainder <= 2 }
{
    let n:i32 = 9 * cast::<i32>(c) + 1600;
    // Divide only nonnegative magnitudes, independent of signed-division conventions.
    let mut q:i32 = 0;
    if n < 0 { q = -((2 - n) / 5); }
    else { q = (n + 2) / 5; }
    return new Converted { tenths:q, remainder:n - 5 * q };
}

#[verified]
#[total]
pub fn fahrenheit_to_celsius(f:i16) -> Converted
    ensures { 9 * result.tenths + result.remainder == 5 * (cast::<i32>(f) - 320) }
    ensures { -4 <= result.remainder && result.remainder <= 4 }
{
    let n:i32 = 5 * (cast::<i32>(f) - 320);
    let mut q:i32 = 0;
    if n < 0 { q = -((4 - n) / 9); }
    else { q = (n + 4) / 9; }
    return new Converted { tenths:q, remainder:n - 9 * q };
}
