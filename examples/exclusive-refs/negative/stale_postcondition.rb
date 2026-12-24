#[verified]
#[total]
fn mutate(r: &mut [i64; 1]) -> i64
    ensures { (*r)[0] == 42 }
{
    (*r)[0] = 42;
    return 0;
}
fn main() -> i64
    ensures { result == 1 }
{
    let mut data: [i64; 1] = [1];
    let value: i64 = mutate(&mut data);
    return data[0];
}
