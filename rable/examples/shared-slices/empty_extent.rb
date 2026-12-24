#[verified]
#[total]
fn length(r: &[bool]) -> u64
    ensures { result == old(*r).len() }
{
    return (*r).len();
}

#[verified]
fn main() -> u64
    ensures { result == 0 }
{
    let empty: [bool; 0] = [];
    let data: [bool; 4] = [true, false, true, false];
    let at_end = &data[4..4];
    return length(at_end) + length(&empty[0..0]);
}
