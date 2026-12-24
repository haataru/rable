// The precondition is mathematically true, but not literal true.
#[verified] #[total]
fn boot_main()->i64 requires {1 == 1} ensures {result == 42} {
    return 42;
}
