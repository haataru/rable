#[verified]
#[total]
fn keep(a: &mut [i64], b: &mut [i64]) {
    return;
}

#[verified]
#[total]
fn alias(r: &mut [i64]) {
    keep(r, r);
}
