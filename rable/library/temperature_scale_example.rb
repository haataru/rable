mod temperature_scale;
use crate::temperature_scale::celsius_to_fahrenheit;
use crate::temperature_scale::fahrenheit_to_celsius;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    // At -40.0 the two scales coincide. 4.2 C is exactly 39.56 F,
    // rounded to 39.6 F: the residual is -2 fifths of a tenth.
    let same = fahrenheit_to_celsius(-400);
    assert(same.tenths == -400 && same.remainder == 0);
    let f = celsius_to_fahrenheit(42);
    assert(f.tenths == 396 && f.remainder == -2);
    let c = fahrenheit_to_celsius(cast::<i16>(f.tenths));
    assert(c.tenths == 42 && c.remainder == 2);
    return cast::<u64>(c.tenths);
}
