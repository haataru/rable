#[verified] #[total]
fn empty()->[u8;0] ensures {result.len() == 0} {
    return [];
}

#[verified]
fn main()->i64 ensures {result == 0} {
    let a:[u8;0] = empty();
    let b = a;
    assert(b.len() == 0);
    return 0;
}
