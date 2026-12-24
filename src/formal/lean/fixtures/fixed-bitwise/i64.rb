#[verified] #[total]
fn left(x:i64)->i64 requires {x == 1} ensures {result == -9223372036854775808} {
    return x << 63;
}
#[verified]
fn main()->i64 ensures {result == -9223372036854775808} {
    let v=left(1);
    assert(v >> 63 == -1);
    assert(v >> 0 == v);
    return v;
}
