#[verified]
#[total]
fn set(r: &mut [i64; 2], i: u64, v: i64) -> i64
    requires { i < 2 }
    ensures { (*r)[i] == v }
    ensures { forall k: u64 in 0..2 { k == i || (*r)[k] == old(*r)[k] } }
    ensures { result == old(*r)[i] }
{
    let before: i64 = (*r)[i];
    (*r)[i] = v;
    return before;
}

#[verified]
fn main() -> i64
    ensures { result == 42 }
{
    let mut data: [i64; 2] = [12, 21];
    let before: i64 = set(&mut data, 0, 42);
    if before == 12 && data[1] == 21 {
        return data[0];
    } else {
        return 0;
    }
}
