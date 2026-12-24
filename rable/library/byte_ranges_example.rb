mod byte_ranges;
use crate::byte_ranges::fill_range;
use crate::byte_ranges::reverse_range;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 1 }
{
    let mut data: [u8; 6] = [11,22,33,44,55,66];
    let reversed: bool = reverse_range(&mut data[1..5], 0, 4);
    assert(reversed);
    assert(data[0]==11 && data[1]==55 && data[2]==44);
    assert(data[3]==33 && data[4]==22 && data[5]==66);
    let filled: bool = fill_range(&mut data[1..5], 1, 3, 99);
    assert(filled);
    assert(data[0]==11 && data[1]==55 && data[2]==99);
    assert(data[3]==99 && data[4]==22 && data[5]==66);
    let denied: bool = fill_range(&mut data[1..5], 3, 0, 0);
    assert(!denied && data[2]==99 && data[5]==66);
    let mut wide: [u8; 8] = [0,1,2,3,4,5,6,7];
    let all: bool = fill_range(&mut wide[0..8], 1, 7, 255);
    assert(all && wide[0]==0 && wide[7]==7);
    assert(wide[1]==255 && wide[2]==255 && wide[3]==255);
    assert(wide[4]==255 && wide[5]==255 && wide[6]==255);
    return 1;
}
