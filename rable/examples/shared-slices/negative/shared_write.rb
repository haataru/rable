#[total]
fn invalid(r: &[i64])->i64 {
    (*r)[0] = 1;
    return (*r)[0];
}
fn main()->i64 { return 0; }
