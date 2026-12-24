struct Point { x: i16, y: i16 }
#[verified]
#[total]
fn wrong(p: Point) -> Point
    requires { p.x == 2 && p.y == 3 }
    ensures { result.x == old(p).x }
{
    return new Point { x: p.y, y: p.x };
}
fn main() -> i64 { return 0; }
