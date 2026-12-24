#[total]
fn unsupported(a: [u8; 16], b: [u8; 16]) -> [u8; 1] {
    return [a[0]];
}
fn main() -> i64 {
    let a: [u8; 16] = [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1];
    let b: [u8; 16] = a;
    let result_array: [u8;1] = unsupported(a,b);
    return 0;
}
