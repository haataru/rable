struct Point { x:i16 }

impl Point {
    #[verified]
    #[total]
    fn get_x(self:Point) -> i16
        requires { self.x >= 0 }
        ensures { result == old(self).x }
    {
        return self.x;
    }
}

fn main() -> i16 {
    let point:Point = new Point { x:-12 };
    return point.get_x();
}
