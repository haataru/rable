pub const CAP: u64 = 2;

pub struct Buffer<T,const N:u64> { data: [T;N] }

impl<Item,const Size:u64> Buffer<Item,const Size> {
    #[verified]
    #[total]
    pub fn first(self:Buffer<Item,const Size>) -> Item
        requires { Size > 0 }
        ensures { result == old(self).data[0] }
    {
        return self.at(0);
    }

    #[verified]
    #[total]
    pub fn at(self:Buffer<Item,const Size>, i:u64) -> Item
        requires { i < Size }
        ensures { result == old(self).data[i] }
    {
        return self.data[i];
    }
}
