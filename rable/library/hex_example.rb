mod outcome;
mod text;
use crate::outcome::Result;
use crate::text::hex::hex_octet;
use crate::text::hex::format_hex_octet;

// This is a source theorem over every u8, not a few sampled roundtrips.
#[verified]
#[total]
fn roundtrip(x: u8) -> u8
    ensures { result == x }
{
    let text: [u8; 2] = format_hex_octet(x);
    let parsed: Result<u8, u8> = hex_octet(&text[0..2]);
    assert(is_variant(parsed, Result::<u8, u8>::Ok));
    return payload(parsed, Result::<u8, u8>::Ok, 0);
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 255 }
{
    let mixed: [u8; 2] = [70, 102];
    let parsed: Result<u8, u8> = hex_octet(&mixed[0..2]);
    assert(is_variant(parsed, Result::<u8, u8>::Ok));
    assert(payload(parsed, Result::<u8, u8>::Ok, 0) == 255);
    return cast::<u64>(roundtrip(255));
}
