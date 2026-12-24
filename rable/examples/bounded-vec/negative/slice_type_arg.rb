#[total]
fn phantom<T,const N:u64>()->u64{return N;}
fn main()->u64{return phantom::<&[u8],const 0>();}
