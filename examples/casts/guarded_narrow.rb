// The contract conversion is only reached under a representability guard.
#[verified]
#[total]
fn checked_octet(x: i64) -> u8
    ensures { (x >= 0 && x <= 255) || result == 0 }
    ensures { x < 0 || x > 255 || result == cast::<u8>(x) }
{
    if 0 <= x && x <= 255 {
        return cast::<u8>(x);
    } else {
        return 0;
    }
}

#[verified]
fn main() -> u8
    ensures { result == 255 }
{
    let rejected: u8 = checked_octet(-1);
    let valid: u8 = checked_octet(255);
    return rejected + valid;
}
