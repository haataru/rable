mod outcome;
mod text;
use crate::outcome::Result;
use crate::text::hex::hex_octet;

#[verified]
#[total]
fn main() -> u64
{
    let data: [u8; 2] = [97, 70];
    let parsed: Result<u8, u8> = hex_octet(&data[0..2]);
    assert(is_variant(parsed, Result::<u8, u8>::Ok));
    assert(payload(parsed, Result::<u8, u8>::Ok, 0) == 176);
    return 0;
}
