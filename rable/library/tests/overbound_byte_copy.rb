mod bytes;
use crate::bytes::copy_from;

#[verified]
#[total]
fn main() -> u64
{
    let src: [u8; 9] = [0, 0, 0, 0, 0, 0, 0, 0, 7];
    let mut dst: [u8; 9] = [0, 0, 0, 0, 0, 0, 0, 0, 0];
    let copied: bool = copy_from(&mut dst[0..9], &src[0..9]);
    if copied { return 1; }
    return 0;
}
