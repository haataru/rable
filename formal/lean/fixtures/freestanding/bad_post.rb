#[verified] #[total]
fn boot_main()->i64 ensures {result == 43} {
    return 21+21;
}
