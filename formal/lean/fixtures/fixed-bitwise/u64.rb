#[verified]
fn main()->u64 ensures {result == 18446744073709551615} {
    let high:u64=9223372036854775808;
    let zero:u64=0;
    assert(high >> 63 == 1);
    assert(high << 0 == high);
    return ~zero;
}
