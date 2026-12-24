enum Reply{Ready([u64;2])}
fn main()->u64 {
    let r=Reply::Ready([42]);
    return 0;
}
