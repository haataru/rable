mod outcome;
mod text;
use crate::outcome::Result;
use crate::text::hex::hex_octet;
use crate::text::hex::LENGTH;

#[verified]
#[total]
fn main() -> u64
{
    let data: [u8; 2] = [103, 48];
    let parsed: Result<u8, u8> = hex_octet(&data[0..2]);
    assert(is_variant(parsed, Result::<u8, u8>::Err));
    assert(payload(parsed, Result::<u8, u8>::Err, 0) == LENGTH);
    return 0;
}
