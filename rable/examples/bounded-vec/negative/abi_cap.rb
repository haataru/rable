struct BoundedVec<T,const N:u64>{cells:[T;N],used:u64}
#[total] fn carry<T,const N:u64>(v:BoundedVec<T,const N>,x:T)->BoundedVec<T,const N>{return v;}
fn main()->u64{
    let v=new BoundedVec<u16,const 30>{cells:[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],used:0};
    let c=carry::<u16,const 30>(v,0);
    return c.used;
}
