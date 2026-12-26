use crate::ratings::Rating as Rated;
pub struct Sample<T> { value:T }

impl<T:Rated> Sample<T> {
    #[total]
    pub fn score(self:Sample<T>)->u64
        ensures { result <= 300 }
    {
        let n:u64 = <T as Rated>::rating(self.value);
        if n > 300 { return 300; }
        return n;
    }

    #[total]
    pub fn measure(self:Sample<T>)->u64
        ensures { result <= 300 }
    { return self.score(); }
}
