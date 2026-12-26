mod outcome;
mod temperature_excursions;
use crate::temperature_excursions::status;

// The scalar object ABI transports seven words; the collection and assessment
// stay ordinary, verified Rable values behind this boundary.
#[verified]
#[total]
fn batch_status(a:i16, b:i16, c:i16, d:i16, used:u64, low:i16, high:i16) -> u64
    ensures { result <= 8 }
    ensures { (result == 7) == (used > 4) }
    ensures { (result == 8) == (used <= 4 && low > high) }
{
    return status([a,b,c,d],used,low,high);
}
