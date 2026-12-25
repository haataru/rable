struct Point {
    x: i16,
    y: i16,
    active: bool
}

#[verified]
#[total]
fn sum(p: Point) -> i16
    requires { -100 <= p.x && p.x <= 100 }
    requires { -100 <= p.y && p.y <= 100 }
    ensures { !p.active || result == old(p).x + old(p).y }
    ensures { p.active || result == 0 }
{
    if p.active {
        return p.x + p.y;
    } else {
        return 0;
    }
}

#[verified]
fn main() -> i16
    ensures { result == 12 }
{
    let x: i16 = 5;
    let y: i16 = 7;
    // Initializer order differs from declaration order.
    let initial: Point = new Point { active: true, y, x };
    let mut copy: Point = initial;
    copy = new Point { y: 5, x: 100, active: false };
    let original_sum: i16 = sum(initial);
    let modified_sum: i16 = sum(copy);
    return original_sum + modified_sum;
}
