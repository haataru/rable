const CAPACITY: u64 = 4;
#[verified]
fn main() -> u64
    ensures { forall CAPACITY: u64 in 0..CAPACITY { CAPACITY < 4 } }
    ensures { result == 3 }
{
    let CAPACITY: u64 = 3;
    let data: [u16; CAPACITY] = [1, 2, 3, 4];
    assert(data.len() == 4);
    return CAPACITY;
}
