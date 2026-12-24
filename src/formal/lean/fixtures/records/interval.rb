struct Interval { lower: i64, upper: i64, active: bool }
#[verified]
#[total]
fn contains(box: Interval, x: i64) -> bool
    ensures { result == (old(box).active && old(box).lower <= old(x) && old(x) <= old(box).upper) }
{
    return box.active && box.lower <= x && x <= box.upper;
}
#[verified]
#[total]
fn main() -> i64 ensures { result == 1 } {
    let b: Interval = new Interval { upper: 10, active: true, lower: 0 };
    if contains(b, 10) { return 1; } else { return 0; }
}
