#[verified]
#[total]
fn advance(r: &mut [u64; 1]) -> u64
    requires { (*r)[0] < 10 }
    ensures { (*r)[0] == old(*r)[0] + 1 }
    ensures { result == (*r)[0] }
{
    (*r)[0] = (*r)[0] + 1;
    return (*r)[0];
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 5 }
{
    let mut data: [u64; 1] = [0];
    let mut i: u64 = 0;
    while i < 5
        invariant { i <= 5 }
        invariant { data[0] == i }
        decreases { 5 - i }
    {
        let temporary: u64 = advance(&mut data);
        i = i + 1;
    }
    return data[0];
}
