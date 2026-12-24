mod bytes;
use crate::bytes::ByteIndex;
use crate::bytes::find_byte;

#[verified]
#[total]
fn main() -> u64
{
    let data: [u8; 9] = [0, 0, 0, 0, 0, 0, 0, 0, 7];
    let found: ByteIndex = find_byte(&data[0..9], 7);
    if is_variant(found, ByteIndex::Some) { return 1; }
    return 0;
}
