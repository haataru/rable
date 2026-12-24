#[verified]
#[total]
fn length(r: &[bool; 0]) -> u64
    ensures { result == (*r).len() }
{
    return (*r).len();
}

#[verified]
fn main() -> u64
    ensures { result == 0 }
{
    let data: [bool; 0] = [];
    return length(&data);
}
