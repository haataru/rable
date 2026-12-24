struct Phantom<T> { marker: bool }
#[verified]
#[total]
fn main() -> i64 {
    let p: Phantom<i8> = new Phantom<i8> { marker: true };
    let q: Phantom<u8> = p;
    if q.marker { return 1; } else { return 0; }
}
