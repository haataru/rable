#[verified]
#[total]
fn main() -> i32 ensures { result == -123000 } {
    let x: i32 = -123456;
    return x + 456;
}
