#[verified]
fn main()->i64 ensures {result == 28} {
    let mut data:[i64;4] = [3,5,7,9];
    if true {
        let s:&mut [i64] = &mut data[1..3];
        s[1] = 11;
        assert(s[0] == 5);
        assert(s[1] == 11);
    }
    return data[0] + data[1] + data[2] + data[3];
}
