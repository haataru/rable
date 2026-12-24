#[verified]
fn main()->u16 ensures {result == 773} {
    let page:u16=3;
    let flags:u16=5;
    let word=(page << 8) | flags;
    assert((word & 255) == 5);
    assert((word >> 8) == 3);
    return word;
}
