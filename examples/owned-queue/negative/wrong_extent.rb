struct Buffer { data: [u16; 2] }
#[verified]
fn main() -> i64 {
    let mut r: Buffer = new Buffer { data: [1, 2] };
    r.data = [3, 4, 5];
    return 0;
}
