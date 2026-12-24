mod bytes;
use crate::bytes::ByteIndex;
use crate::bytes::equal;
use crate::bytes::starts_with;
use crate::bytes::find_byte;
use crate::bytes::copy_from;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 4 }
{
    let src: [u8; 5] = [9, 7, 0, 7, 8];
    let mut dst: [u8; 6] = [1, 2, 3, 4, 5, 6];
    let copied: bool = copy_from(&mut dst[1..5], &src[0..4]);
    assert(copied);
    assert(dst[0] == 1 && dst[5] == 6);
    let same: bool = equal(&dst[1..5], &src[0..4]);
    assert(same);
    let prefix: bool = starts_with(&dst[1..5], &src[0..2]);
    assert(prefix);
    let found: ByteIndex = find_byte(&dst[1..5], 7);
    assert(is_variant(found, ByteIndex::Some));
    assert(payload(found, ByteIndex::Some, 0) == 1);
    let denied: bool = copy_from(&mut dst[0..1], &src[0..2]);
    assert(!denied && dst[0] == 1);
    return 4;
}
