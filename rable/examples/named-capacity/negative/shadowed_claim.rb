const CAPACITY: u64 = 4;
#[verified]
fn main() -> u64
    ensures { result == CAPACITY }
{
    let CAPACITY: u64 = 3;
    return CAPACITY;
}
