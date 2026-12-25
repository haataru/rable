#[verified]
fn main() -> u64
    ensures { result == 0xf000_0000_0003_e8af }
{
    let high:u64 = 0xf000_0000_0000_0000;
    let mask:u64 = 0b1010_0101;
    let delta:u64 = 0o12;
    let count:u64 = 1_000;
    return high | (mask + delta) | (count << 8);
}
