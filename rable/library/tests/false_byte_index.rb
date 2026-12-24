mod bytes;
use crate::bytes::ByteIndex;
use crate::bytes::find_byte;

#[verified]
#[total]
fn main() -> u64
{
    let data: [u8; 3] = [9, 7, 7];
    let found: ByteIndex = find_byte(&data[0..3], 7);
    assert(is_variant(found, ByteIndex::Some));
    assert(payload(found, ByteIndex::Some, 0) == 2);
    return 0;
}
