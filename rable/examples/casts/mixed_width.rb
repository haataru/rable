// Widen each octet before performing arithmetic that would overflow u8.
#[verified]
#[total]
fn payload_length(high: u8, low: u8) -> u16
    ensures { result == cast::<u16>(high) * 256 + cast::<u16>(low) }
{
    let upper: u16 = cast::<u16>(high);
    let lower: u16 = cast::<u16>(low);
    return upper * 256 + lower;
}

#[verified]
fn main() -> u16
    ensures { result == 65535 }
{
    return payload_length(255, 255);
}
