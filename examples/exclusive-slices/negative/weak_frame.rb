// The implementation preserves cell 1, but its contract does not promise that.
#[verified]
#[total]
fn write_first(r: &mut [i64])
    requires { (*r).len() == 2 }
    ensures { (*r)[0] == 42 }
{
    (*r)[0] = 42;
}

#[verified]
fn main() -> i64
    ensures { result == 7 }
{
    let mut backing: [i64; 4] = [9, 1, 7, 8];
    write_first(&mut backing[1..3]);
    return backing[2];
}
