#[verified]
#[total]
fn main() -> u32 {
    let x: i64 = 4294967296;
    return cast::<u32>(x);
}
