#[verified]
fn main()->u64 {
    for i:u64 in 2..2 invariant {false} {}
    return 0;
}
