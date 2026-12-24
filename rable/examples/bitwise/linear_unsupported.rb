// Ordinary finite-bit verification can prove the nibble rotation is its own
// inverse. The independent linear integer certificate cannot silently
// represent that bitvector obligation.
#[verified]
#[total]
fn entry(word: u8) -> u8
    ensures { ((result >> 4) | (result << 4)) == old(word) }
{
    return (word << 4) | (word >> 4);
}
