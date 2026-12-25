struct Point { x:i16, y:i16 }

impl Point {
    #[verified]
    #[total]
    fn sum(self:Point) -> i16
        requires { -100 <= self.x && self.x <= 100 }
        requires { -100 <= self.y && self.y <= 100 }
        ensures { result == old(self).x + old(self).y }
    {
        return self.x + self.y;
    }

    #[verified]
    #[total]
    fn replace_x(self:Point, x:i16) -> Point
        ensures { result.x == x && result.y == old(self).y }
    {
        return new Point { x, y:self.y };
    }
}

#[verified]
fn main() -> i16
    ensures { result == 12 }
{
    let original:Point = new Point { x:5, y:7 };
    let changed:Point = original.replace_x(0);
    assert(changed.x == 0 && changed.y == 7);
    return original.sum();
}
