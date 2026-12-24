mod bytes;
use crate::bytes::copy_from;

#[verified]
#[total]
fn main() -> u64
{
    let src: [u8; 1] = [65];
    let mut dst: [u8; 3] = [9, 0, 7];
    let copied: bool = copy_from(&mut dst[1..2], &src[0..1]);
    assert(copied);
    assert(dst[0] == 65);
    return 0;
}
