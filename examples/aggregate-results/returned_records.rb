struct Point { x: i16, y: i16 }

#[verified]
#[total]
fn translated(p: Point, dx: i16) -> Point
    requires { -100 <= p.x && p.x <= 100 }
    requires { -100 <= dx && dx <= 100 }
    ensures { result.x == old(p).x + dx }
    ensures { result.y == old(p).y }
{
    return new Point { y: p.y, x: p.x + dx };
}

#[verified]
#[total]
fn x_of(p: Point) -> i16
    ensures { result == p.x }
{
    return p.x;
}

#[verified]
fn main() -> i16
    ensures { result == 19 }
{
    let original: Point = new Point { x: 5, y: 7 };
    let mut first: Point = translated(original, 1);
    let second: Point = translated(original, 2);
    first = new Point { x: 3, y: 1 };

    // Independent result slots, a direct field projection and a returned value
    // forwarded by value to a scalar helper.
    let third: i16 = translated(original, 4).x;
    return first.x + x_of(second) + third;
}
