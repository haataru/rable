pub struct Sample<T,const N:u64> {value:T}

impl<T,const N:u64> Sample<T,const N> {
    #[total]
    pub fn fallback<U>(self:Sample<T,const N>, value:U)->U
        ensures { result == old(value) }
    { return value; }

    #[total]
    pub fn capacity<U>(self:Sample<T,const N>, marker:U)->u64
        ensures { result == N }
    { return N; }
}
