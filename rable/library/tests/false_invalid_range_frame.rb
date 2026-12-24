mod byte_ranges;
use crate::byte_ranges::reverse_range;
#[verified]
#[total]
fn main() -> u8
    ensures { result == 8 }
{
    let mut data: [u8; 3] = [1,2,3];
    let ok: bool = reverse_range(&mut data[0..3], 0, 18446744073709551615);
    assert(!ok);
    return data[0];
}
