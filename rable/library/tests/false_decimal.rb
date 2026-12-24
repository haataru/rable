mod outcome;
mod text;
use crate::outcome::Result;
use crate::text::decimal::decimal_octet;

#[verified]
#[total]
fn main() -> bool
    ensures { result }
{
    let data: [u8; 3] = [50,53,54]; // "256" does not fit in an octet.
    let parsed: Result<u8,u8> = decimal_octet(&data[0..3]);
    return is_variant(parsed, Result::<u8,u8>::Ok);
}
