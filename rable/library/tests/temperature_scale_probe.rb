mod temperature_scale;
use crate::temperature_scale::celsius_to_fahrenheit;
use crate::temperature_scale::fahrenheit_to_celsius;

// This scalar ABI probe transports signed results offset by 65536.
#[verified]
#[total]
fn sample(x:i16, from_f:bool, remainder:bool) -> u64 {
    if from_f {
        let v = fahrenheit_to_celsius(x);
        if remainder { return cast::<u64>(65536 + v.remainder); }
        return cast::<u64>(65536 + v.tenths);
    }
    let v = celsius_to_fahrenheit(x);
    if remainder { return cast::<u64>(65536 + v.remainder); }
    return cast::<u64>(65536 + v.tenths);
}
