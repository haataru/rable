// Round a byte count to whole units of a positive size.
pub struct RoundedSize { units:u64, bytes:u64, fits:bool }

#[verified]
#[total]
pub fn round_up(bytes:u64, unit:u64) -> RoundedSize
    requires { unit > 0 }
    ensures { (result.units == 0) == (bytes == 0) }
    ensures { bytes <= result.units * unit }
    ensures { result.units == 0 || (result.units - 1) * unit < bytes }
    ensures { result.fits == (result.units * unit <= 18446744073709551615) }
    ensures { !result.fits || result.bytes == result.units * unit }
    ensures { result.fits || result.bytes == 0 }
{
    if bytes == 0 {
        return new RoundedSize { units:0, bytes:0, fits:true };
    }
    // Computing bytes + unit - 1 would overflow for some valid inputs.
    let units:u64 = (bytes - 1) / unit + 1;
    let limit:u64 = 18446744073709551615;
    if units > limit / unit {
        return new RoundedSize { units, bytes:0, fits:false };
    }
    return new RoundedSize { units, bytes:units * unit, fits:true };
}
