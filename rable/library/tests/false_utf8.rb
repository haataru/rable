mod outcome;
mod text;
use crate::text::utf8::utf8_width_at;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 3 }
{
    let surrogate: [u8; 3] = [237,160,128]; // U+D800 is not a scalar.
    return utf8_width_at(&surrogate[0..3], 0);
}
