#[verified]
#[total]
fn main() -> i64
    ensures { result == 0 }
{
    let mut left: i64 = 10;
    while left > 0
        invariant { left >= 0 }
        invariant { left <= 10 }
        decreases { left }
    {
        left = left - 1;
    }
    return left;
}
