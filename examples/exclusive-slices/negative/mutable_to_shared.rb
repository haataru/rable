#[verified]
#[total]
fn read(r: &[i64]) -> u64 {
    return (*r).len();
}

#[verified]
#[total]
fn invalid(r: &mut [i64]) -> u64 {
    return read(r);
}
