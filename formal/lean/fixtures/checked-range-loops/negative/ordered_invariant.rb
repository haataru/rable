#[verified]
fn main()->u64 {
    for i:u64 in 2..3 invariant {i==3} {}
    return 0;
}
