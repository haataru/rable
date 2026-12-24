mod codec;
mod status;
use crate::codec::roundtrip;
use crate::codec::encode;
use crate::codec::count;
use crate::codec::flags;
use crate::status::set_dirty;
use crate::status::clear_dirty;
use crate::status::toggle_valid;

// Complete status update on the full u8 domain: decode/re-encode, mark dirty,
// toggle validity, then clear dirty while preserving count and reserved bit.
#[verified]
#[total]
fn exercise(word: u8) -> u8
    ensures { result == ((old(word) ^ 64) & ~32) }
    ensures { (result & 31) == (old(word) & 31) }
    ensures { (result & 128) == (old(word) & 128) }
    ensures { (result & 32) == 0 }
{
    let restored: u8 = roundtrip(word);
    let marked: u8 = set_dirty(restored);
    let toggled: u8 = toggle_valid(marked);
    return clear_dirty(toggled);
}

#[verified]
#[total]
fn main() -> u8
    ensures { result == 202 }
{
    let header: u8 = encode(10, 5);
    let updated: u8 = exercise(header);
    assert(count(updated) == 10);
    assert(flags(updated) == 6);
    return updated;
}
