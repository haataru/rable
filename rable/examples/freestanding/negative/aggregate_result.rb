#[verified]
#[total]
fn entry() -> [u8; 2]
    ensures { result[0] == 0 && result[1] == 42 }
{
    return [0, 42];
}
