struct Point { x: i16, y: i16, active: bool }

#[verified]
fn bad(p: Point) -> i16
    requires { p.x == 2 && p.y == 3 && p.active }
    ensures { result == p.x }
{
    return p.y;
}
