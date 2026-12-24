mod bytes;
use crate::bytes::find_offset;

#[verified]
#[total]
fn main() -> u64
{
    let data: [u8; 17] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7];
    return find_offset(&data[0..17], 7);
}
