mod outcome;
mod text;
use crate::text::utf8::utf8_valid_up_to;

// Embedded NUL, then U+00A2, U+20AC, U+1F600. Offset 10 starts a
// truncated three-byte scalar; the final A is not a continuation.
#[verified]
#[total]
fn main() -> u64
    ensures { result <= 12 }
{
    let bytes: [u8; 12] = [0,194,162,226,130,172,240,159,152,128,226,65];
    return utf8_valid_up_to(&bytes[0..12]);
}
