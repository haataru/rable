// ASCII-only normalization on one arbitrary byte. No encoding assumption,
// I/O, allocation, or validation of a multi-byte text sequence.
#[verified]
#[total]
pub fn uppercase_ascii(value:u8) -> u8
    ensures { value < 97 || value > 122 || result == value - 32 }
    ensures { (value >= 97 && value <= 122) || result == value }
{
    if value >= 97 && value <= 122 { return value - 32; }
    return value;
}
