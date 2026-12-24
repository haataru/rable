#[verified]
fn main() -> u64
    ensures { result == 0 }
{
    let data: [bool; 4] = [true, false, true, false];
    let at_end: &[bool] = &data[4..4];
    let at_start: &[bool] = &data[0..0];
    return at_start.len() + at_end.len();
}
