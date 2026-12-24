// The invariant holds; the termination promise does not.
#[verified]
#[total]
fn main() -> i64
    ensures { result == 0 }
{
    let mut left: i64 = 2;
    while left > 0
        invariant { left >= 0 }
        decreases { left }
    {
        left = left;
    }
    return left;
}
