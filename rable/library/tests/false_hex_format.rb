mod outcome;
mod text;
use crate::text::hex::format_hex_octet;

#[verified]
#[total]
fn main() -> u64
{
    let formatted: [u8; 2] = format_hex_octet(255);
    assert(formatted[0] == 70);
    return 0;
}
