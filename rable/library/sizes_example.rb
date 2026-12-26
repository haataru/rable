mod sizes;
use crate::sizes::round_up;

// Fixed-size serialized records are grouped in 4096-byte blocks.
#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    let normal = round_up(116736,4096);
    assert(normal.fits && normal.units == 29 && normal.bytes == 118784);
    let aligned = round_up(53248,4096);
    assert(aligned.fits && aligned.units == 13 && aligned.bytes == 53248);
    let overflow = round_up(18446744073709551615,4096);
    assert(!overflow.fits && overflow.units == 4503599627370496 && overflow.bytes == 0);
    return normal.units + aligned.units;
}
