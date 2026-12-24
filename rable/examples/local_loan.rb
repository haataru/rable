// The exclusive loan exists only in the then-block. The owner is usable again
// after the block; no pointer escapes or crosses the native process boundary.
#[verified]
fn main() -> i64
    ensures { result == 7 }
{
    let mut counter: i64 = 3;
    if counter < 5 {
        let r: &mut i64 = &mut counter;
        *r = *r + 4;
    }
    return counter;
}
