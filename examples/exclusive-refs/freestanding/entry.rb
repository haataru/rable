#[verified]
#[total]
fn mutate(r: &mut [i64; 2]) -> i64
    ensures { (*r)[0] == 42 }
    ensures { (*r)[1] == old(*r)[1] }
{
    (*r)[0] = 42;
    return (*r)[0];
}
#[verified]
#[total]
fn boot_value() -> i64
    ensures { result == 42 }
{
    let mut data: [i64; 2] = [1, 2];
    let value: i64 = mutate(&mut data);
    return data[0];
}
