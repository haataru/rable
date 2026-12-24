struct BoundedVec<T,const N:u64>{cells:[T;N],used:u64}
#[total] fn count<T,const N:u64>(v:BoundedVec<T,const N>)->u64{return v.used;}
fn main()->u64{
    let v=new BoundedVec<u16,const 2>{cells:[0,0],used:0};
    return count::<u16,const 1>(v);
}
