mod outcome;
mod temperature_excursions;
use crate::temperature_excursions::status;

// In tenths of a degree: samples 1 and 2, not the isolated low at 0, trigger.
#[verified]
#[total]
fn main() -> u64
    ensures { result == 4 }
{
    return status([-22,91,92,70],4,20,80);
}
