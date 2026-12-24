#[verified]
#[total]
fn read(r: &[i64; 4]) -> i64
    ensures { result == old(*r)[2] }
{
    return (*r)[2];
}

#[verified]
#[total]
fn boot_value() -> i64
    ensures { result == 42 }
{
    let data: [i64; 4] = [1, 2, 42, 4];
    return read(&data);
}
