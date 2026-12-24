struct Cells { data: [u16; 2] }
struct Buffer { storage: Cells }
#[verified]
fn main() -> i64 {
    let r: Buffer = new Buffer { storage: new Cells { data: [1, 2] } };
    r.storage.data[0] = 42;
    return 0;
}
