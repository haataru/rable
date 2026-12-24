// Backing length exceeds the logical slice limit; only the selected extent
// is passed as pointer and length.
#[verified]
#[total]
fn last(r: &[u16]) -> u16
    requires { (*r).len() == 6 }
    ensures { result == old(*r)[5] }
{
    return (*r)[5];
}

#[verified]
fn main() -> u16
    ensures { result == 65535 }
{
    let data: [u16; 70] = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 65535];
    return last(&data[64..70]);
}
