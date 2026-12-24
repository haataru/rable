mod bytes;
use crate::bytes::copy_from;

#[verified]
#[total]
fn main() -> u64
{
    let mut data: [u8; 2] = [9, 7];
    let copied: bool = copy_from(&mut data[0..1], &data[1..2]);
    if copied { return 1; }
    return 0;
}
