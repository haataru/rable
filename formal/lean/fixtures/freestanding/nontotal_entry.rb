#[verified]
fn boot_main()->i64 ensures {result == 42} {
    return 42;
}
