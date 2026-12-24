#[verified] #[total]
fn boot_main(x:i64)->i64 ensures {result == x} {
    return x;
}
