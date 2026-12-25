pub struct Point { x:i64 }

impl Point {
    #[total]
    fn x(self:Point) -> i64
        ensures { result == old(self).x }
    {
        return self.x;
    }

    #[total]
    pub fn get(self:Point) -> i64
        ensures { result == old(self).x }
    {
        return self.x();
    }
}
