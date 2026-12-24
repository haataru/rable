#[verified] #[total]
fn boot_main()->[i64;2] ensures {result[0] == 1} ensures {result[1] == 2} {
    return [1,2];
}
