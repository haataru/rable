mod byte_ranges;
use crate::byte_ranges::fill_range;
#[verified]
#[total]
fn main() -> u8
    ensures { result == 99 }
{
    let mut data: [u8; 4] = [1,2,3,4];
    let ok: bool = fill_range(&mut data[0..4], 1, 3, 99);
    assert(ok);
    return data[3];
}
