mod byte_ranges;
use crate::byte_ranges::reverse_range;
#[verified]
#[total]
fn main() -> bool {
    let mut data: [u8; 5] = [1,2,3,4,5];
    return reverse_range(&mut data[0..5], 0, 5);
}
