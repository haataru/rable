mod byte_ranges;
use crate::byte_ranges::fill_range;
#[verified]
#[total]
fn main() -> bool {
    let mut data: [u8; 9] = [0,1,2,3,4,5,6,7,8];
    return fill_range(&mut data[0..9], 0, 9, 0);
}
