#[verified]
#[total]
fn set(r: &mut [i64; 2], value: i64) -> ()
    ensures { (*r)[0] == value }
    ensures { (*r)[1] == old(*r)[1] }
{
    (*r)[0] = value;
}

#[verified]
#[total]
fn forward(r: &mut [i64; 2], value: i64)
    ensures { (*r)[0] == value }
    ensures { (*r)[1] == old(*r)[1] }
{
    set(r, value);
    return;
}

#[verified]
fn main() -> i64
    ensures { result == 42 }
{
    let mut data: [i64; 2] = [1, 2];
    forward(&mut data, 42);
    return data[0];
}
