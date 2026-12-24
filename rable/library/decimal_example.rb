mod outcome;
mod text;
use crate::text::decimal::decimal_octet;
use crate::outcome::Result;

#[verified]
#[total]
fn main() -> u8
    ensures { result == 255 }
{
    let data: [u8; 5] = [58, 50, 53, 53, 59];
    let parsed: Result<u8,u8> = decimal_octet(&data[1..4]);
    match parsed {
        Result::<u8,u8>::Ok(value) => { return value; },
        Result::<u8,u8>::Err(error) => { return 0; },
    }
}
