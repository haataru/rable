pub struct Point { x:i64 }

impl Point {
    #[total]
    pub fn get(self:Point) -> i64
        requires { self.x < 9223372036854775807 }
        ensures { result == old(self).x + 1 }
    {
        return self.x + 1;
    }
}
