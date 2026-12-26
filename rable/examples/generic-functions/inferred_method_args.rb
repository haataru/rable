struct Header<T,const N:u64>{value:T}
impl<T,const N:u64> Header<T,const N>{
    #[total]
    fn fallback<E>(self:Header<T,const N>,error:E)->E
        ensures{result==old(error)}
    {return error;}
    #[total]
    fn capacity<E>(self:Header<T,const N>,error:E)->u64
        ensures{result==N}
    {return N;}
}
#[verified]
#[total]
fn main()->u64 ensures {result==42} {
    let header:Header<u8,const 2>=new Header<u8,const 2>{value:1};
    let err:u64=40;
    return header.fallback(err)+header.capacity(false);
}
