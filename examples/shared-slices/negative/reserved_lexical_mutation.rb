#[total]
fn mutate(r: &mut [i64;4])->i64 { (*r)[0] = 9; return 0; }
#[total]
fn consume(r: &[i64], x:i64)->i64 { return x; }
fn main()->i64 {
    let mut data:[i64;4] = [1,2,3,4];
    let s = &data[1..3];
    return consume(s, mutate(&mut data));
}
