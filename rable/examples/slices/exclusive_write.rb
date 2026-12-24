#[verified]
fn main() -> i64
    ensures { result == 36 }
{
    let mut data: [i64; 4] = [10, 20, 30, 40];
    if true {
        let s: &mut [i64] = &mut data[1..3];
        s[0] = 17;
        s[1] = 19;
    }
    // Exclusive slice has gone out of scope, exposing the same backing array.
    return data[1] + data[2];
}
