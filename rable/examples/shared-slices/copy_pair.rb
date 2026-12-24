#[verified]
#[total]
fn first_pair(r: &[i64]) -> [i64; 2]
    requires { (*r).len() >= 2 }
    ensures { result[0] == old(*r)[0] }
    ensures { result[1] == old(*r)[1] }
{
    return [(*r)[0], (*r)[1]];
}

#[verified]
fn main() -> i64
    ensures { result == 42 }
{
    let data: [i64; 4] = [1, 12, 3, 4];
    let mut copy: [i64; 2] = first_pair(&data[1..3]);
    copy[0] = 30;
    return copy[0] + data[1];
}
