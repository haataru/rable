mod byte_ranges;
use crate::byte_ranges::reverse_range;
#[verified]
#[total]
fn main() -> u8
    ensures { result == 20 }
{
    let mut data: [u8; 4] = [10,20,30,40];
    let ok: bool = reverse_range(&mut data[0..4], 1, 3);
    assert(ok);
    return data[1];
}
