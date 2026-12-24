// A compact page-fragment header: bits 0..4 are the occupied-word count,
// bits 5..7 hold dirty, valid and reserved status. All operations use u8.
#[verified]
#[total]
pub fn encode(count: u8, flags: u8) -> u8
    requires { count <= 31 && flags <= 7 }
    ensures { result == ((count & 31) | (flags << 5)) }
    ensures { (result & 31) == count }
    ensures { (result >> 5) == flags }
{
    return (count & 31) | (flags << 5);
}

#[verified]
#[total]
pub fn count(word: u8) -> u8
    ensures { result == (word & 31) }
    ensures { result <= 31 }
{
    return word & 31;
}

#[verified]
#[total]
pub fn flags(word: u8) -> u8
    ensures { result == (word >> 5) }
    ensures { result <= 7 }
{
    return word >> 5;
}

#[verified]
#[total]
pub fn roundtrip(word: u8) -> u8
    ensures { result == old(word) }
{
    let occupied: u8 = count(word);
    let status: u8 = flags(word);
    return encode(occupied, status);
}
