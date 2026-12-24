struct BoundedVec<T,const N:u64>{cells:[T;N],used:u64}
#[verified]
#[total]
fn broken<T,const N:u64>(v:BoundedVec<T,const N>,x:T)->BoundedVec<T,const N>
    requires {v.used<=N}
{
    let mut copy=v;
    copy.cells[copy.used]=x;
    return copy;
}
fn main()->u16 {
    let empty=new BoundedVec<u16,const 0>{cells:[],used:0};
    let invalid=broken::<u16,const 0>(empty,9);
    return cast::<u16>(invalid.used);
}
