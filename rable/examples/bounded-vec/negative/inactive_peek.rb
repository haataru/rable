struct BoundedVec<T,const N:u64>{cells:[T;N],used:u64}
#[verified]
#[total]
fn peek<T,const N:u64>(v:BoundedVec<T,const N>, index:u64)->T
    requires {index<v.used && v.used<=N}
    ensures {result==old(v).cells[index]}
{return v.cells[index];}
fn main()->u16 {
    let empty=new BoundedVec<u16,const 2>{cells:[9,9],used:0};
    return peek::<u16,const 2>(empty,0);
}
