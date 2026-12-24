#[verified]
#[total]
fn boot_value() -> i64
    ensures { result == 42 }
{
    let mut data: [i64; 3] = [1, 2, 3];
    if true {
        let s: &mut [i64] = &mut data[1..2];
        s[0] = 42;
    }
    return data[1];
}
