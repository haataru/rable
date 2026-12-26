mod outcome;
mod temperature_excursions;
use crate::outcome::Option;
use crate::temperature_excursions::Excursion;
use crate::temperature_excursions::HeaderCheck;
use crate::temperature_excursions::check_header;
use crate::temperature_excursions::first_excursion;

// The readings, count and limits can all be supplied by another module.
// Match the header once; the successful branch needs no second bounds check.
#[verified]
#[total]
fn first_or_diagnostic(values:[i16;4], used:u64, low:i16, high:i16) -> u64
    ensures { (result == 6) == (used > 4) }
    ensures { (result == 7) == (used <= 4 && low > high) }
    ensures { (result == 1) == (used >= 2 && used <= 4 && low <= high &&
        ((values[0] < low && values[1] < low) || (values[0] > high && values[1] > high))) }
    ensures { result <= 7 }
{
    let header = check_header(used,low,high);
    match header {
        HeaderCheck::TooManySamples(n) => {
            assert(n == used);
            return 6;
        },
        HeaderCheck::InvertedLimits(lower,upper) => {
            assert(lower == low && upper == high);
            return 7;
        },
        HeaderCheck::Ready(h) => {
            let found = first_excursion(values,h.used,h.low,h.high);
            match found {
                Option::<Excursion>::None => { return 0; },
                Option::<Excursion>::Some(a) => { return 1 + a.first; },
            }
        },
    }
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 14 }
{
    let values:[i16;4] = [91,92,20,80];
    // Too many takes precedence even for an inverted calibration.
    return first_or_diagnostic(values,5,80,20) + first_or_diagnostic(values,4,80,20)
        + first_or_diagnostic(values,4,20,80);
}
