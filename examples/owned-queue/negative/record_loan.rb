struct Buffer { data: [u16; 2] }
#[verified]
fn main() -> i64 {
    let mut r: Buffer = new Buffer { data: [1, 2] };
    let view = &r;
    r.data[0] = 42;
    return 0;
}
