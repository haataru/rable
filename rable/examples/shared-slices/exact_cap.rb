#[verified]
#[total]
fn last(r: &[u8]) -> u8
    requires { (*r).len() == 64 }
    ensures { result == old(*r)[63] }
{
    return (*r)[63];
}

#[verified]
fn main() -> u8
    ensures { result == 42 }
{
    let data: [u8; 65] = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 42];
    return last(&data[1..65]);
}
